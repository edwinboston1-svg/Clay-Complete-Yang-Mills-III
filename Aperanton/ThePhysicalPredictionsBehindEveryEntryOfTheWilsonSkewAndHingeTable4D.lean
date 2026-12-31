/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheWholeTranslatedSkewAndHingeTableForTheOrderedSixLinkWilsonPairs4D

/-!
# From relative coordinates to the two actual conditional predictions

A choice on the translated torus gives two finite sets of physical
bonds. The restored face is kept at three refreshed bonds when the
hinge is read by the first observable. The stronger planar bound
requires two protected full faces and a missing hinge.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Aperanton.WilsonHaarContraction4D.SkewCost
open Aperanton.LatticeGaugeModel4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.SkewFrame
open Aperanton.WilsonHaarContraction4D.SkewTable
open Aperanton.WilsonHaarContraction4D.DualPrediction (Free restoration build_choice)
open Aperanton.WilsonHaarContraction4D.HingeTariff (Costs two_cost planar_cost cheaper same)
open Aperanton.WilsonHaarContraction4D.HingePrediction (boundary Protected)
open Aperanton.WilsonHaarContraction4D.TwoReturns (Pack)
open Aperanton.PairsOfOnePlane4D (far_sides)
open Aperanton.PairsOfTwoPlanes4D (across mem_sideOrder)
open Aperanton.WalkRoundTwoSquares4D (mem_map_fst_sixWalk)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP)
open Aperanton.SomeLinksOfASquare4D (someLinks mem_someLinks)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice_val_of_mem walkChoice_val_of_not_mem)
open private sixAt from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private far_other from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private fixes over_face from Aperanton.TwoDifferentSkewPredictionsForEachSignedWilsonStrip4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "P" => Plaquette3D Λ
local notation "J" => descChoice 11

theorem in_loop (d : Desc) (e : E) :
    trL (-origin d) e ∈ loop d.mvs ↔ e ∈ support (J d) := by
  have h : e ∈ support (J d) ↔ e ∈ (walkD d).map Prod.fst := by
    rw [support,Finset.mem_filter]
    by_cases he : e ∈ (walkD d).map Prod.fst
    · have heq : (J d e : ℕ) = 1 := walkChoice_val_of_mem he
      exact ⟨fun _ ↦ he,fun _ ↦ ⟨Finset.mem_univ e,by omega⟩⟩
    have heq : (J d e : ℕ) = 0 := walkChoice_val_of_not_mem he
    exact ⟨fun hn ↦ by have := hn.2; omega,fun he' ↦ (he he').elim⟩
  rw [h,SkewFrame.shifted,List.mem_map]
  refine ⟨fun h ↦ ⟨_,h,by simp [trL]⟩,?_⟩
  rintro ⟨x,hx,rfl⟩
  simpa [trL] using hx

private lemma side (a : Pack) (e : E)
    (h : (∃ k, k ≠ a.i ∧ plaqLinks3D a.p k = e) ∨
         (∃ k, k ≠ a.j ∧ plaqLinks3D a.q k = e)) :
    e ∈ support (TwoReturns.index a) :=
by
  have hh : (TwoReturns.index a e : ℕ) = 1 := by
    apply walkChoice_val_of_mem
    rw [mem_map_fst_sixWalk]
    rcases h with ⟨k,hk,he⟩|⟨k,hk,he⟩
    · exact .inl (mem_someLinks.mpr ⟨k,mem_sideOrder a.i k hk,he⟩)
    · exact .inr (mem_someLinks.mpr ⟨k,mem_sideOrder a.j k hk,he⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,by omega⟩

private lemma disjoint_bits {l r : List E} (h : ∀ e ∈ l, e ∉ r) :
    bits l &&& bits r = 0 := by
  unfold bits
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and,testBit_maskOf,testBit_maskOf]
  by_cases he : i ∈ l.map lcode
  · have hn : i ∉ r.map lcode := by
      obtain ⟨e,hl,rfl⟩ := List.mem_map.mp he
      rintro hi
      obtain ⟨f,hf,heq⟩ := List.mem_map.mp hi
      exact h e hl (lcode_injective heq ▸ hf)
    simp [hn]
  · simp [he]

private lemma raised {e : E} (d : Desc) (p : P) (i : Fin 4)
    (he : e ∈ three (trP (-origin d) p) i) (hl : e ∈ loop d.mvs) :
    ∃ k, k ≠ i ∧ plaqLinks3D p k ∈ support (J d) := by
  obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp he
  rw [plaqLinks3D_trP] at hl
  exact ⟨k,(mem_othersOf _ _).mp hk,(in_loop d _).mp hl⟩

theorem covered_row {d : Desc} {z : Strip}
    (hs : Disjoint (support (J d)) (support (TwoReturns.index (pack z)))) :
    covered d.mvs (pack (move (-origin d) z)) = true := by
  obtain ⟨hp,hq,hi,hj,_⟩ := coordinates (-origin d) z
  apply beq_iff_eq.mpr
  apply disjoint_bits
  intro e he h
  rw [visible,hp,hq,hi,hj] at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨k,hk,ht⟩ := raised d _ _ h he
    exact Finset.disjoint_left.mp hs ht (side _ _ (.inl ⟨k,hk,rfl⟩))
  · obtain ⟨k,hk,ht⟩ := raised d _ _ h he
    exact Finset.disjoint_left.mp hs ht (side _ _ (.inr ⟨k,hk,rfl⟩))

theorem read_iff (d : Desc) (z : Strip) :
    reads d.mvs (pack (move (-origin d) z)) = true ↔ hinge (pack z) ∈ support (J d) := by
  obtain ⟨hp,_,hi,_,_⟩ := coordinates (-origin d) z
  rw [reads,bit,hinge,hp,hi,plaqLinks3D_trP,in_loop]
  rfl

private lemma through_links (v : V) (p : P) (ks : List (Fin 4)) (e : E)
    (h : e ∈ someLinks p ks) : trL v e ∈ someLinks (trP v p) ks := by
  obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp h
  exact mem_someLinks.mpr ⟨k,hk,plaqLinks3D_trP v p k⟩

private lemma all_sides (p : P) (k : Fin 4) :
    plaqLinks3D p k ∈ boundary p :=
  mem_someLinks.mpr ⟨k,(show ∀ i : Fin 4, i ∈ [0,1,2,3] by decide) k,rfl⟩

private lemma planarity {z : Strip} (h : along z = true) :
    ∀ e ∈ three (pack z).q (pack z).j, FarFromSome (pack z).p (othersOf (pack z).i) e := by
  intro e he
  obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp he
  cases z with
  | inl x => exact far_other (far_sides x.1 x.2 _ ((mem_othersOf _ _).mp hk))
  | inr x => cases h

private lemma use_tariff {d : Desc} {a : Pack} {hit : Bool} (hd : d ∈ sixAt 3)
    (hs : Disjoint (support (J d)) (support (TwoReturns.index a)))
    (hh : hit = false → plaqLinks3D a.q a.j ∉ support (J d))
    (hl : a.l = across a.j)
    (hf : positive d.mvs hit (trP (-origin d) a.p) a.i (trP (-origin d) a.q) a.j) :
    Costs d a (tariff d.mvs hit (trP (-origin d) a.p) a.i (trP (-origin d) a.q) a.j) := by
  let v := -origin d
  let x := refresh (trP v a.p) a.i (trP v a.q) a.j
  let y := SkewTable.face (trP v a.q) a.j hit
  obtain ⟨A,ha,hu,hu'⟩ := realization hd x hf.1
  obtain ⟨B,hb,hv,hv'⟩ := realization hd y hf.2
  have hA : Apart A.toList (TwoReturns.links a) := by
    refine separated (origin d) x _ A ?_ hu'
    intro e he
    rcases List.mem_append.mp he with he|he
    · exact List.mem_append.mpr (.inl (through_links _ _ _ _ he))
    obtain rfl := List.mem_singleton.mp he
    apply List.mem_append.mpr
    exact .inr (List.mem_singleton.mpr (by rw [hl,plaqLinks3D_trP]))
  have hB : Apart B.toList (restoration a hit) := by
    refine separated (origin d) y _ B ?_ hv'
    intro e he
    unfold y SkewTable.face
    split
    · next h => rw [restoration,ite_eq_left h] at he; exact through_links _ _ _ _ he
    · next h => rw [restoration,ite_eq_right h] at he; exact through_links _ _ _ _ he
  have hp := two_cost hd (build_choice hs hh hu hv hA hB)
  rw [ha,hb] at hp
  exact hp

private lemma cheaper_turn {d : Desc} {z : Strip} (hd : d ∈ sixAt 3)
    (hs : Disjoint (support (J d)) (support (TwoReturns.index (pack z))))
    (hf : ready d.mvs (move (-origin d) z)) :
    let a := pack z
    let b := pack (move (-origin d) z)
    let h := reads d.mvs b
    Costs d a (min (tariff d.mvs h b.p b.i b.q b.j)
      (tariff d.mvs h b.q b.j b.p b.i)) := by
  let a := pack z
  let h := reads d.mvs (pack (move (-origin d) z))
  have hm : h = false → plaqLinks3D a.p a.i ∉ support (J d) := by
    intro hh he
    have ht : h = true := (read_iff d z).mpr he
    simp [hh] at ht
  have hl : a.l = across a.j := by unfold a; cases z <;> rfl
  obtain ⟨b,hp,hq,hi,hj,hb,he,_⟩ := HingeEnergy.flip a
  obtain ⟨hp',hq',hi',hj',_⟩ := coordinates (-origin d) z
  dsimp only
  obtain ⟨h₁,h₂,_⟩ := hf
  rw [hp',hq',hi',hj'] at h₁ h₂ ⊢
  apply cheaper he
  · exact use_tariff hd hs (fun hh ↦ by rw [← a.hinge]; exact hm hh) hl h₁
  have ht : Disjoint (support (J d)) (support (TwoReturns.index b)) := by
    rw [he]
    exact hs
  have hh : h = false → plaqLinks3D b.q b.j ∉ support (J d) := by
    rw [hq,hj]
    exact hm
  have hf' : positive d.mvs h (trP (-origin d) b.p) b.i (trP (-origin d) b.q) b.j := by
    rw [hp,hq,hi,hj]
    exact h₂
  have hr := use_tariff hd ht hh (hb.trans (congrArg across hj.symm)) hf'
  rw [hp,hq,hi,hj] at hr
  exact hr

private lemma use_planar {d : Desc} {z : Strip} (hd : d ∈ sixAt 3)
    (hs : Disjoint (support (J d)) (support (TwoReturns.index (pack z))))
    (hf : ready d.mvs (move (-origin d) z))
    (ht : (along (move (-origin d) z) && !reads d.mvs (pack (move (-origin d) z))) = true) :
    Costs d (pack z) (HingeTariff.planar
      (size d.mvs (bits (both (pack (move (-origin d) z)))))) := by
  let a := pack z
  let l := both (pack (move (-origin d) z))
  obtain ⟨A,hA,ha,hf'⟩ := realization hd l (hf.2.2 ht)
  obtain ⟨hp,hq,_,_,hm⟩ := coordinates (-origin d) z
  have hl : l = boundary (trP (-origin d) a.p) ++ boundary (trP (-origin d) a.q) := by
    unfold l
    rw [both,hp,hq]
  have hh : plaqLinks3D a.p a.i ∉ support (J d) := by
    intro he
    have ht' := (read_iff d z).mpr he
    simp [ht'] at ht
  have hp' : ∀ e ∈ boundary a.p, e ∉ support (J d) := by
    intro e he
    obtain ⟨k,_,rfl⟩ := mem_someLinks.mp he
    by_cases h : k = a.i
    · rwa [h]
    exact fun hx ↦ Finset.disjoint_left.mp hs hx (side a _ (.inl ⟨k,h,rfl⟩))
  have hq' : ∀ e ∈ boundary a.q, e ∉ support (J d) := by
    intro e he
    obtain ⟨k,_,rfl⟩ := mem_someLinks.mp he
    by_cases h : k = a.j
    · rwa [h,← a.hinge]
    exact fun hx ↦ Finset.disjoint_left.mp hs hx (side a _ (.inr ⟨k,h,rfl⟩))
  have left (e) (he : e ∈ boundary a.p) : trL (-origin d) e ∈ l :=
    hl.symm ▸ List.mem_append.mpr (.inl (through_links _ _ _ _ he))
  have right (e) (he : e ∈ boundary a.q) : trL (-origin d) e ∈ l :=
    hl.symm ▸ List.mem_append.mpr (.inr (through_links _ _ _ _ he))
  have hu : Apart A.toList (TwoReturns.links a) := by
    refine separated (origin d) l _ A ?_ hf'
    intro e he
    rcases List.mem_append.mp he with he|he
    · obtain ⟨k,_,rfl⟩ := mem_someLinks.mp he
      exact left _ (all_sides _ k)
    exact right e ((List.mem_singleton.mp he).symm ▸ all_sides a.q a.l)
  rw [Bool.and_eq_true] at ht
  have hu' : Protected d a A :=
    ⟨ha,planarity (hm ▸ ht.1),
      separated _ l _ A left hf',separated _ l _ A right hf',
      fixes hp',fixes hq',(over_face a ha hs hu).1⟩
  have ht' := planar_cost hd hu'
  rw [hA] at ht'
  exact ht'

theorem price {d : Desc} {z : Strip} (hd : d ∈ sixAt 3)
    (hs : Disjoint (support (J d)) (support (TwoReturns.index (pack z)))) :
    Costs d (pack z) (fee d.mvs (move (-origin d) z)) := by
  have hf := funded (picked hd) (covered_row hs)
  have hm := cheaper_turn hd hs hf
  unfold fee
  dsimp only
  split
  · next h => exact same hm (use_planar hd hs hf h)
  exact hm

end
end Aperanton.WilsonHaarContraction4D.SkewCost
