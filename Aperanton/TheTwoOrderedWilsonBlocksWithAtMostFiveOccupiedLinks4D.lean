/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheFullSquareOfTheRepeatedFourBondWilsonLevels4D

/-!
# All surviving small supports in the two ordered remainders

The positive bonds are simple edges of the bipartite side-four torus.
Every used endpoint has at least two incident support edges, even for a doubled
representation. With five or fewer bonds this forces a four-cycle. The
two slots can share arbitrary links. A smaller set of spins is needed
when the repeated assignment belongs to the deep square.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.RepeatedRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.FourBondSpins
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
  (WalkIdx card_plaquettes_side_four card_lines_side_four)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkLinks)
open private touches separates_bonds scalar_eigen from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private has_next active forced_loop from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open private four_walk_size from
  Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D

noncomputable section
local notation "M" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "V" => Site3D M
local notation "E" => Link3D M
local notation "I₂" => (Pattern × Pattern)

private def color (x : V) : Bool := ((x 0).val + (x 1).val + (x 2).val) % 2 == 1

set_option maxHeartbeats 3200000 in
-- Check both colors across all periodic seams by kernel reduction.
private lemma colors : ∀ (x y z : ZMod (2*2)) (i : Fin 3),
    color ![x,y,z] ≠ color (shiftSite3D ![x,y,z] i) := by decide +kernel

private def pick (b : Bool) (e : E) : V :=
  if color e.1 = b then e.1 else shiftSite3D e.1 e.2

private lemma encodes (b : Bool) (e : E) (v : V) :
    pick b e = v ↔ touches v e ∧ color v = b := by
  obtain ⟨x,i⟩ := e
  have he : ![x 0,x 1,x 2] = x := by funext j; fin_cases j <;> rfl
  have hn := colors (x 0) (x 1) (x 2) i
  rw [he] at hn
  simp only [pick,touches]
  split
  next hh =>
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl,hh⟩
    · rintro ⟨rfl|rfl,hv⟩
      · rfl
      · exact (hn (hh.trans hv.symm)).elim
  next hh =>
    have ht : color (shiftSite3D x i) = b := by
      revert hn hh
      cases color x <;> cases color (shiftSite3D x i) <;> cases b <;> decide
    constructor
    · rintro rfl
      exact ⟨Or.inr rfl,ht⟩
    · rintro ⟨rfl|rfl,hv⟩
      · exact (hh hv).elim
      · rfl

private lemma count_color {m n : Pattern} (hc : actualCell m n ≠ 0) (b : Bool) :
    ((support m).image (pick b)).card * 2 ≤ (support m).card := by
  let S := support m
  have h (z : V) (hz : z ∈ S.image (pick b)) :
      2 ≤ ∑ _ ∈ S.filter (fun a ↦ pick b a = z), 1 := by
    obtain ⟨e,he,hz⟩ := Finset.mem_image.mp hz
    obtain ⟨ht,hcol⟩ := (encodes b e z).mp hz
    obtain ⟨f,hf,hne,htf⟩ := has_next hc z e he ht
    have hs : ({f,e} : Finset E) ⊆ S.filter (fun a ↦ pick b a = z) :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨hf,(encodes b f z).mpr ⟨htf,hcol⟩⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨he,hz⟩))
    simpa [hne] using Finset.card_le_card hs
  have hu := Finset.sum_le_sum h
  rw [Finset.sum_fiberwise_of_maps_to (g := pick b)
    (fun e he ↦ Finset.mem_image_of_mem (pick b) he)] at hu
  simpa [S] using hu

theorem support_gap {m n : Pattern} (hc : actualCell m n ≠ 0)
    (hs : (support m).card ≤ 5) : (support m).card ≤ 4 := by
  have hi : (support m).card ≤
      (((support m).image (pick false)) ×ˢ ((support m).image (pick true))).card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ (pick false e,pick true e)) ?_ ?_
    · intro e he
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he,Finset.mem_image_of_mem _ he⟩
    · intro e _ f _ h
      by_contra hef
      obtain ⟨z,ht,hn⟩ := separates_bonds e f hef
      apply hn
      have he := (encodes (color z) e z).mpr ⟨ht,rfl⟩
      have heq : pick (color z) e = pick (color z) f := by
        cases color z
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      exact ((encodes (color z) f z).mp (heq.symm.trans he)).1
  rw [Finset.card_product] at hi
  exact hi.trans (Nat.mul_le_mul (show ((support m).image (pick false)).card ≤ 2 by
    have := count_color hc false; omega)
    (show ((support m).image (pick true)).card ≤ 2 by have := count_color hc true; omega))

theorem classified {m n : Pattern} (hc : actualCell m n ≠ 0)
    (hs : (support m).card ≤ 5) (hd : 6 ≤ labelDegree m) :
    ∃ (w : WalkIdx) (k : Fin 13), 2 ≤ k.val ∧ labelDegree m = 4 * k.val ∧ m = paint w k := by
  have hh := support_gap hc hs
  obtain ⟨k,_,hk,he,hl,_⟩ := uniform_four hc hh (by omega)
  have hb : active (binary (support m)) = support m := binary_support _
  have hn : (support m).Nonempty := Finset.card_pos.mp (by omega)
  have ha : ∀ z e, e ∈ active (binary (support m)) → touches z e →
      ∃ f ∈ active (binary (support m)), f ≠ e ∧ touches z f := by
    rw [hb]
    exact has_next hc
  obtain ⟨w,hw⟩ := forced_loop ha (hb.symm ▸ hn) (by rw [binary_degree,hk])
  rw [hb] at hw
  have hu := Finset.eq_of_subset_of_card_le hw (by rw [hk,four_walk_size])
  refine ⟨w,k,by omega,hl,?_⟩
  funext e
  rw [he,paint,hu]

theorem covered {m n : Pattern} (hc : actualCell m n ≠ 0)
    (hs : (support m).card ≤ 5) (hd : 6 ≤ labelDegree m) :
    m ∈ repeatedSet ∧ (10 ≤ labelDegree m → m ∈ highSet) := by
  obtain ⟨w,k,hk,hl,he⟩ := classified hc hs hd
  have ha : k ∈ spins := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
  exact ⟨Finset.mem_image.mpr ⟨(w,k),Finset.mem_product.mpr ⟨Finset.mem_univ _,ha⟩,he.symm⟩,
    fun ht ↦ Finset.mem_image.mpr ⟨(w,k),Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨ha,by change 3 ≤ k.val; omega⟩⟩,he.symm⟩⟩

end
end Aperanton.WilsonHaarContraction4D.RepeatedRows
