/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RationalCostsForBothOrientationsOfTheSignedSixLinkWilsonPrediction4D

/-!
# Two alternating triples and the test against every incident face

The calculation is on links of the original periodic torus. Each step
retains its positive link, including a negative step through a seam.
A marked link and every link on any of its incident faces must miss
the opposite update set. No condition is imposed on links outside
the selected triples beyond the separate held-observable test.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace Aperanton.WilsonHaarContraction4D.SkewFrame
open Aperanton.LatticeGaugeModel4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairsOfOnePlane4D (trStep)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D MutuallyFree)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP)
open Aperanton.ClassesOfPairsOfSquares4D (trL_injective)
open Aperanton.WilsonHaarContraction4D.DualPrediction (Free)
open private sixAt from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private shadow on_face near bonds from
  Aperanton.TheOrderedMultiplicityOfTwoOverlappingWilsonStripsAtOneSharedLink4D
open private moves_shift from
  Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ

def skewShapes := shapesH.filter fun s ↦ s.2.length == 3
def origin (d : Desc) := siteOf d.c0 d.c1 d.c2
def loop (ms : List ℕ) := (walkOf (0:V) (ms.map moveOfCode)).map Prod.fst
def triple (ms : List ℕ) (s : Bool) :=
  let w := loop ms
  let i := if s then 1 else 0
  [w.getD i (0,0),w.getD (i+2) (0,0),w.getD (i+4) (0,0)]

def bits (l : List E) := maskOf (l.map lcode)
theorem bit (l : List E) (e : E) :
    (bits l).testBit (lcode e) = true ↔ e ∈ l := by
  rw [bits,testBit_maskOf,decide_eq_true_eq,List.mem_map]
  exact ⟨fun ⟨a,ha,h⟩ ↦ lcode_injective h ▸ ha, fun h ↦ ⟨e,h,rfl⟩⟩

def admissible (ms : List ℕ) (s : Bool) : Bool :=
  let a := triple ms s
  nodupB (a.map lcode) && (nonAdjB (a.map lcode) &&
    a.all fun x ↦ (bits (loop ms)).testBit (lcode x))

set_option maxHeartbeats 2500000 in
-- Check both alternating triples for every skew shape on the periodic graph.
private theorem all_shapes :
    skewShapes.all (fun p ↦ admissible p.1 false && admissible p.1 true) = true := by
  decide +kernel

theorem picked {d : Desc} (hd : d ∈ sixAt 3) :
    (d.mvs,d.fr) ∈ skewShapes := by
  obtain ⟨h,h'⟩ := List.mem_filter.mp hd
  obtain ⟨s,hs,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  exact List.mem_filter.mpr ⟨hs,h'⟩

theorem shifted (d : Desc) :
    (walkD d).map Prod.fst = (loop d.mvs).map (trL (origin d)) := by
  have h := moves_shift (origin d) (0:V) (d.mvs.map moveOfCode)
  rw [zero_add] at h
  change (walkOf (origin d) _).map Prod.fst = _
  rw [h,loop,List.map_map,List.map_map]
  rfl

theorem available {d : Desc} (hd : d ∈ sixAt 3) (s : Bool) :
    (triple d.mvs s).Nodup ∧ MutuallyFree (triple d.mvs s).toFinset ∧
    ∀ x ∈ triple d.mvs s, trL (origin d) x ∈ (walkD d).map Prod.fst := by
  have h₀ := List.all_eq_true.mp all_shapes _ (picked hd)
  rw [Bool.and_eq_true] at h₀
  have ht : admissible d.mvs s = true := by
    cases s
    · exact h₀.1
    · exact h₀.2
  simp only [admissible,Bool.and_eq_true,List.all_eq_true] at ht
  refine ⟨(nodup_of_nodupB ht.1).of_map _,
    mutuallyFree_of_codes (fun x hx ↦ List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩)
      ht.2.1,?_⟩
  rw [shifted]
  exact fun x hx ↦ List.mem_map.mpr ⟨_,(bit _ x).mp (ht.2.2 _ hx),rfl⟩

def clear (x : E) (b : ℕ) : Bool := (bits (x :: shadow [x]) &&& b) == 0

private lemma avoids {x y : E} {l : List E} (h : clear x (bits l) = true)
    (hy : y ∈ l) : y ∉ x :: shadow [x] := by
  intro ht
  have he := congrArg (fun n : ℕ ↦ n.testBit (lcode y)) (beq_iff_eq.mp h)
  simp [(bit _ _).mpr ht,(bit _ _).mpr hy] at he

private lemma incident {p : Plaquette3D Λ} (i j : Fin 4) :
    plaqLinks3D p j ∈ shadow [plaqLinks3D p i] := by
  have hp := near (p := p) (on_face.mpr ⟨i,rfl⟩)
  exact List.mem_flatMap.mpr ⟨_,List.mem_singleton_self _,
    List.mem_flatMap.mpr ⟨p,hp,on_face.mpr ⟨j,rfl⟩⟩⟩

theorem separated (v : V) (l m : List E) (T : Finset E)
    (hm : ∀ e ∈ m, trL (-v) e ∈ l)
    (ht : ∀ e ∈ T, clear (trL (-v) e) (bits l) = true) :
    Apart T.toList m := by
  constructor
  · exact fun e h h' ↦ avoids (ht e (Finset.mem_toList.mp h))
      (hm e h') (List.mem_cons_self)
  intro p i j hi hj
  have h := ht _ (Finset.mem_toList.mp hi)
  have h' := hm _ hj
  rw [← plaqLinks3D_trP] at h h'
  exact avoids h h' (List.mem_cons_of_mem _ (incident i j))

def pick (ms : List ℕ) (b : ℕ) (s : Bool) := (triple ms s).filter fun x ↦ clear x b
def size (ms : List ℕ) (b : ℕ) :=
  max (pick ms b false).length (pick ms b true).length

theorem realization {d : Desc} (hd : d ∈ sixAt 3) (l : List E)
    (hpos : 1 ≤ size d.mvs (bits l)) :
    ∃ T : Finset E, T.card = size d.mvs (bits l) ∧ Free d T ∧
      ∀ e ∈ T, clear (trL (-origin d) e) (bits l) = true := by
  let v := origin d
  obtain ⟨s,hs⟩ : ∃ s, (pick d.mvs (bits l) s).length = size d.mvs (bits l) := by
    unfold size
    rcases le_total (pick d.mvs (bits l) false).length (pick d.mvs (bits l) true).length with h|h
    · exact ⟨true,(max_eq_right h).symm⟩
    · exact ⟨false,(max_eq_left h).symm⟩
  let B := (pick d.mvs (bits l) s).toFinset
  let T := B.image (trL v)
  obtain ⟨hn,hf,hw⟩ := available hd s
  have map (e : E) (he : e ∈ T) :
      trL (-v) e ∈ triple d.mvs s ∧ clear (trL (-v) e) (bits l) = true := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have heq : trL (-v) (trL v x) = x := by simp [trL]
    rw [heq]
    exact List.mem_filter.mp (List.mem_toFinset.mp hx)
  have ht : T.card = size d.mvs (bits l) := by
    rw [Finset.card_image_of_injective _ (trL_injective _),
      show B.card = (pick d.mvs (bits l) s).length from
        List.toFinset_card_of_nodup (hn.filter _),hs]
  refine ⟨T,ht,⟨ht.symm ▸ hpos,?_,?_,?_⟩,fun e he ↦ (map e he).2⟩
  · rw [ht,← hs]
    exact (List.length_filter_le _ _).trans (by simp [triple])
  · intro p i j hi hj
    apply hf (trP (-v) p) i j
    · rw [plaqLinks3D_trP]
      exact List.mem_toFinset.mpr (map _ hi).1
    · rw [plaqLinks3D_trP]
      exact List.mem_toFinset.mpr (map _ hj).1
  · intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact hw x (List.mem_filter.mp (List.mem_toFinset.mp hx)).1

end
end Aperanton.WilsonHaarContraction4D.SkewFrame
