/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThreeActionFacesCoverEachShortOctagonOnThePeriodicWilsonSlice4D

/-!
# Remove all three-panel covers from the four-update masks
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OctagonThin
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.PairSumFourSix4D (rep mem_sites64 shiftD shiftD_zero_coords length_sites64)
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.LengthsSixAndEightPaid4D (descsK)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree plaqLinks3D)
open Aperanton.WilsonHaarContraction4D.JointDiagonal (keys)
open Aperanton.WilsonHaarContraction4D.WindOct (book book_good Four)
open Aperanton.WilsonHaarContraction4D.DirectedRows (compatible)
open Aperanton.WilsonHaarContraction4D.OctagonAxis (colour Colour)
open Aperanton.WilsonHaarContraction4D.JointScreen (Entry)
open Aperanton.WilsonHaarContraction4D.OctagonCover (smallShapes)
open Aperanton.WilsonHaarContraction4D.OctagonAxis (catalogue colour_shift)
open Aperanton.WilsonHaarContraction4D.OctagonGram (chosen Eligible)
open private of_length from Aperanton.TheThreeCutCountsOfAllListedWilsonOctagons4D
open private clip from Aperanton.TheSimultaneousPredictionBlocksOfTheOrderedWilsonOctagonSquare4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

local notation "J" => descChoice 11


def shortBook := ofShapes smallShapes
def zero : Colour := (false,false,false)
def narrow (c : Colour) :=
  if c = zero then
    ofShapes (shapesO.filter (fun s ↦ colour (rep s) == zero && !(s.2.length == 3))) ++
    descsK.filter (fun d ↦ colour d == zero)
  else catalogue c

def number (c : Colour) : ℕ := if c = zero then 4800 else OctagonAxis.number c

set_option maxRecDepth 46000 in
set_option maxHeartbeats 14000000 in
-- Evaluate the three-link list and all of its cut characters.
theorem short_data :
    smallShapes.length = 132 ∧ smallShapes.all (fun s ↦ colour (rep s) == zero) = true := by
  decide +kernel

theorem short_size : shortBook.length = 8448 := by
  rw [shortBook,of_length,short_data.1]

theorem short_colour {d : Desc} (hd : d ∈ shortBook) : colour d = zero := by
  obtain ⟨s,hs,y,hy,rfl⟩ := mem_ofShapes hd
  exact (colour_shift (List.mem_filter.mp hs).1 hy).trans
    (beq_iff_eq.mp (List.all_eq_true.mp short_data.2 s hs))

set_option maxRecDepth 46000 in
set_option maxHeartbeats 18000000 in
-- The zero sector omits the 132 shapes and retains all eligible shorter orbits.
theorem size (c : Colour) : (narrow c).length = number c := by
  by_cases h : c = zero
  · subst c
    rw [narrow,ite_eq_left rfl,List.length_append,of_length]
    decide +kernel
  rw [narrow,number,ite_eq_right h,ite_eq_right h,OctagonAxis.census]

theorem restrict {d : Desc} (hd : d ∈ book) {A : Finset E}
    (ha : A.card = 4) (hf : MutuallyFree A) (hr : ∀ e ∈ A, e ∈ (walkD d).map Prod.fst) :
    J d ∈ keys (narrow (colour d)) := by
  by_cases hz : colour d = zero
  · rw [hz,narrow,ite_eq_left rfl]
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,?_,rfl⟩)
    have h : d ∈ descsO ∨ d ∈ descsK := by
      simp only [book,List.mem_append,List.mem_filter] at hd
      tauto
    rw [List.mem_append]
    rcases h with h|h
    · obtain ⟨s,hs,y,hy,rfl⟩ := mem_ofShapes h
      have hu := (colour_shift hs hy).symm.trans hz
      obtain ⟨h₀,h₁,h₂⟩ := mem_sites64.mp hy
      have hn : (s.2.length == 3) = false := by
        by_contra! hn
        have hm : shiftD y (rep s) ∈ shortBook := List.mem_flatMap.mpr
          ⟨s,List.mem_filter.mpr ⟨hs,by simpa using hn⟩,
            List.mem_map.mpr ⟨y,hy,(shiftD_zero_coords y h₀ h₁ h₂ s).symm⟩⟩
        have hx := OctagonCover.three hm A hf hr
        omega
      exact .inl (List.mem_flatMap.mpr ⟨s,List.mem_filter.mpr ⟨hs,by simp [hu,hn]⟩,
        List.mem_map.mpr ⟨y,hy,(shiftD_zero_coords y h₀ h₁ h₂ s).symm⟩⟩)
    exact .inr (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr hz⟩)
  rw [narrow,ite_eq_right hz]
  exact OctagonAxis.member hd

def sector (c : Colour) := keys (narrow c) ×ˢ keys (narrow c)


private theorem sum_bound {α : Type} (D : Finset α)
    (S : Colour → Finset α) (h : ∀ p ∈ D, ∃ c, p ∈ S c)
    (hc : ∀ c, (S c).card ≤ number c * number c) : D.card ≤ 211897344 := by
  classical
  have hi : D ⊆ Finset.univ.biUnion S := by
    intro p hp
    obtain ⟨c,ht⟩ := h p hp
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,ht⟩
  refine (Finset.card_le_card hi).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun c _ ↦ hc c).trans ?_))
  change (∑ c : Colour, number c * number c) ≤ 211897344
  decide +kernel

private lemma capacity (c : Colour) : (sector c).card ≤ number c * number c := by
  have hm : (keys (narrow c)).card ≤ number c := by
    unfold keys
    exact (List.toFinset_card_le _).trans (by rw [List.length_map,size])
  rw [sector,Finset.card_product]
  exact Nat.mul_le_mul hm hm

theorem count : chosen.card ≤ 211897344 := by
  classical
  refine sum_bound chosen sector ?_ capacity
  rintro ⟨m,n⟩ hp
  have hu : Eligible (m,n) := (Finset.mem_filter.mp hp).2
  obtain ⟨hc,A,B,d,hd,g,hg,hm,hn,h⟩ := hu
  change J d = m at hm
  change J g = n at hn
  subst m n
  refine ⟨colour d,Finset.mem_product.mpr ⟨restrict hd h.size h.free h.read,?_⟩⟩
  rw [OctagonAxis.same hd hg hc]
  exact restrict hg h.size' h.free' h.read'

theorem upper : OctagonGram.clipped < 0.000016948488 := by
  classical
  have h := clip chosen fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hc : (chosen.card : ℝ) ≤ 211897344 := by exact_mod_cast count
  exact h.2.trans_lt ((mul_le_mul_of_nonneg_right hc
    (show 0 ≤ OctagonGram.rate by unfold OctagonGram.rate; positivity)).trans_lt
      (by norm_num [OctagonGram.rate]))

theorem paid : chargeOn chosen < 0.000016948488 :=
  OctagonGram.budget.1.trans_lt upper

end
end Aperanton.WilsonHaarContraction4D.OctagonThin
