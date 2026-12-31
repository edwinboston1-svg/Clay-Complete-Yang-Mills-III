/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoProtectedPrefixesOfAnOrderedPairOfWilsonSkewHexagons4D

/-!
# Price the two predictors of a skew pair by their relative displacement

A single test includes all wrap identifications. Require both held tests
and absence of a common face. The law is unchanged on unused links.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SkewDisplacement
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice nodup_sites_walkD descsH_sites)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.SkewFrame
open Aperanton.WilsonHaarContraction4D.SkewPairs (used Chain cap)
open Aperanton.WilsonHaarContraction4D.SkewCost (in_loop)
open Aperanton.WalksByMovesOnTheTorus4D (lcode siteOf)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP)
open Aperanton.ClassesOfPairsOfSquares4D (trL_injective)
open Aperanton.RunsOfAWalk4D (Apart)
open private read_ct sixAt six_valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private fixes from Aperanton.TwoDifferentSkewPredictionsForEachSignedWilsonStrip4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11

abbrev Tag := List ℕ × V
def rel (d g : Desc) : Tag := (g.mvs,origin g - origin d)
def shapes (ms : List ℕ) (v : V) : List (List E) :=
  [false,true].flatMap fun flag ↦ [0,1,2].map fun n ↦
    ((triple ms flag).rotate n).map (trL v)

def ok (x y : List E) (n : ℕ) (a b : List E) :=
  (a.take n).all (fun e ↦ !(bits y).testBit (lcode e) && clear e (bits (b.take n))) &&
    (b.take n).all fun e ↦ !(bits x).testBit (lcode e)

def enough (ms : List ℕ) (r : Tag) (n : ℕ) :=
  (shapes ms 0).any fun a ↦ (shapes r.1 r.2).any fun b ↦
    ok (loop ms) ((loop r.1).map (trL r.2)) n a b

theorem rel_inj (d : Desc) {g g' : Desc} (h : rel d g = rel d g') : J g = J g' := by
  have hm : g.mvs = g'.mvs := congrArg Prod.fst h
  have he : origin g = origin g' := by
    have hx : origin g - origin d = origin g' - origin d := congrArg Prod.snd h
    simpa using congrArg (· + origin d) hx
  have hw : walkD g = walkD g' := by
    unfold walkD
    unfold origin at he
    rw [he,hm]
  unfold descChoice
  rw [hw]

private lemma alignment (d g : Desc) (e : E) :
    trL (-origin d) e ∈ (loop g.mvs).map (trL (origin g - origin d)) ↔ e ∈ support (J g) := by
  rw [← in_loop,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    have hu := congrArg (trL (origin d - origin g)) h
    have ht : a = trL (-origin g) e := by
      simpa [trL,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hu
    rwa [← ht]
  intro h
  exact ⟨_,h,by simp [trL,sub_eq_add_neg,add_assoc,add_left_comm,add_comm]⟩

private lemma shape {d g : Desc} (h : g ∈ sixAt 3) (a : List E)
    (ha : a ∈ shapes g.mvs (origin g - origin d)) :
    ∃ i j k : E, Chain g i j k ∧ a.map (trL (origin d)) = [i,j,k] := by
  obtain ⟨s,_,h'⟩ := List.mem_flatMap.mp ha
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp h'
  let b := (triple g.mvs s).rotate n
  let t := b.map (trL (origin g))
  have he : (b.map (trL (origin g - origin d))).map (trL (origin d)) = t := by
    rw [List.map_map]
    exact List.map_congr_left fun e _ ↦ by
      simp [trL,sub_eq_add_neg,add_comm,add_left_comm]
  obtain ⟨hn,hf,hs⟩ := available h s
  have len : t.length = 3 := by simp [t,b,triple]
  have nt : t.Nodup := (List.nodup_rotate.mpr hn).map (trL_injective _)
  have free : MutuallyFree t.toFinset := by
    intro p i j hi hj
    have hmem {e : E} (h₀ : e ∈ t.toFinset) : trL (-origin g) e ∈ (triple g.mvs s).toFinset := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h₀)
      simpa [trL,b] using hx
    apply hf (trP (-origin g) p)
    · rw [plaqLinks3D_trP]
      exact hmem hi
    · rw [plaqLinks3D_trP]
      exact hmem hj
  have seen (e : E) (he : e ∈ t) : e ∈ (walkD g).map Prod.fst := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact hs _ (by simpa [b] using hx)
  obtain ⟨i,j,k,hijk⟩ : ∃ i j k, t = [i,j,k] := by
    generalize t = l at len ⊢
    match l with
    | [i,j,k] => exact ⟨i,j,k,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  rw [hijk] at nt free seen
  exact ⟨i,j,k,⟨nt,by simpa using free,seen⟩,he.trans hijk⟩

private lemma back (d : Desc) {a : List E} {i j k e : E}
    (h : a.map (trL (origin d)) = [i, j, k]) (n : ℕ) (he : e ∈ used n i j k) :
    trL (-origin d) e ∈ a.take n := by
  rw [used,← h,← List.map_take] at he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  simpa [trL] using hx

theorem charge_at {d g : Desc} (hd : d ∈ sixAt 3) (hg : g ∈ sixAt 3)
    {n : ℕ} (hl : 1 ≤ n) (hh : n ≤ 3) (ht : enough d.mvs (rel d g) n = true) :
    actualCell (J d) (J g) ≤ 0.23527 ^ 12 * cap n ^ 2 := by
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp ht
  obtain ⟨b,hb,hc⟩ := List.any_eq_true.mp h
  unfold ok at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨ha',hb'⟩ := hc
  have good (e) (he : e ∈ a.take n) := List.all_eq_true.mp ha' e he
  simp only [Bool.and_eq_true] at good
  obtain ⟨i,j,k,hi,hij⟩ := shape (d := d) hd a (by simpa using ha)
  obtain ⟨x,y,z,hx,hxy⟩ := shape (d := d) hg b hb
  have hl₁ := fun {e : E} (h : e ∈ used n i j k) ↦ back d hij n h
  have hl₂ := fun {e : E} (h : e ∈ used n x y z) ↦ back d hxy n h
  apply SkewPairs.pair hd hg hi hx hl hh
  · intro e he he'
    have hmem := (alignment d g e).mpr he'
    have ht := (good _ (hl₁ (Finset.mem_toList.mp he))).1
    have hu := (bit _ _).mpr hmem
    simp [rel,hu] at ht
  · intro e he he'
    have ht := List.all_eq_true.mp hb' _ (hl₂ (Finset.mem_toList.mp he))
    simp [(bit _ _).mpr ((in_loop d e).mpr he')] at ht
  exact separated (origin d) (b.take n) _ _
    (fun _ h ↦ hl₂ (Finset.mem_toList.mp h))
    (fun _ h ↦ (good _ (hl₁ h)).2)

end
end Aperanton.WilsonHaarContraction4D.SkewDisplacement
