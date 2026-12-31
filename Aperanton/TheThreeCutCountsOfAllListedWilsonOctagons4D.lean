/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheJointKernelOfTwoFamiliesOfProjectedWilsonReadings4D

/-!
# Cut signatures and the ordered square of the listed octagons
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OctagonAxis
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.PairSumFourSix4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.LengthsSixAndEightPaid4D (descsK)
open Aperanton.WilsonHaarContraction4D.JointDiagonal (keys)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (flag flag_iff)
open private crossing from Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open Aperanton.WilsonHaarContraction4D.WindOct (book book_good)
open Aperanton.WilsonHaarContraction4D.DirectedRows (compatible)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

local notation "J" => descChoice 11

abbrev Colour := Bool × Bool × Bool

def colour (d : Desc) : Colour := (flag 0 d,flag 1 d,flag 2 d)

private def sameAt (s : List ℕ × List ℕ) (j : ℕ) :=
  colour (shiftD (j,j,j) (rep s)) == colour (rep s)

set_option maxRecDepth 55000 in
set_option maxHeartbeats 50000000 in
-- All translated seams on the 615 ordinary shapes.
private theorem sites :
    shapesO.all (fun s ↦ [0,1,2,3].all (sameAt s)) = true := by decide +kernel

private def coord (y : ℕ × ℕ × ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then y.1 else if i = 1 then y.2.1 else y.2.2

private theorem translated (y : ℕ × ℕ × ℕ) (i : Fin 3) (c : ℕ) :
    crossing i (sc y.1 y.2.1 y.2.2 c) =
    crossing i (sc (coord y i) (coord y i) (coord y i) c) := by
  have h (p q r : ℕ) :
      sc p q r c / 3 % 4 = sh p (c/3%4) ∧
      sc p q r c / 12 % 4 = sh q (c/12%4) ∧
      sc p q r c / 48 % 4 = sh r (c/48%4) ∧
      sc p q r c % 3 = c%3 :=
    code_parts (sh_lt _ _) (sh_lt _ _) (sh_lt _ _) (Nat.mod_lt _ (by decide))
  have a := h y.1 y.2.1 y.2.2
  have b := h (coord y i) (coord y i) (coord y i)
  unfold crossing
  rw [a.2.2.2,b.2.2.2]
  have he : sc y.1 y.2.1 y.2.2 c / (3 * 4^i.val) % 4 =
      sc (coord y i) (coord y i) (coord y i) c / (3 * 4^i.val) % 4 := by
    fin_cases i
    · exact a.1.trans b.1.symm
    · exact a.2.1.trans b.2.1.symm
    exact a.2.2.1.trans b.2.2.1.symm
  rw [he]

private theorem flag_shift {s : List ℕ × List ℕ} (hs : s ∈ shapesO)
    {y : ℕ × ℕ × ℕ} (hy : y ∈ sites64) (i : Fin 3) :
    flag i (shiftD y (rep s)) = flag i (rep s) := by
  let j := coord y i
  have hj : j ∈ ([0,1,2,3] : List ℕ) := by
    obtain ⟨h₀,h₁,h₂⟩ := mem_sites64.mp hy
    simp only [j,coord,List.mem_cons,List.not_mem_nil]
    split_ifs <;> omega
  have he := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp sites s hs) j hj)
  have hi : flag i (shiftD (j,j,j) (rep s)) = flag i (rep s) := by
    simp only [colour,Prod.mk.injEq] at he
    fin_cases i
    · exact he.1
    · exact he.2.1
    exact he.2.2
  rw [← hi,flag,flag,codesD_shiftD _ (rep_valid hs),codesD_shiftD _ (rep_valid hs),
    List.map_map,List.map_map]
  have hh : (crossing i ∘ sc y.1 y.2.1 y.2.2) = crossing i ∘ sc j j j :=
    funext (translated y i)
  rw [hh]

theorem colour_shift {s : List ℕ × List ℕ} (hs : s ∈ shapesO)
    {y : ℕ × ℕ × ℕ} (hy : y ∈ sites64) :
    colour (shiftD y (rep s)) = colour (rep s) := by
  rw [colour,flag_shift hs hy,flag_shift hs hy,flag_shift hs hy]
  rfl

def catalogue (c : Colour) := ofShapes (shapesO.filter (fun s ↦ colour (rep s) == c)) ++
  descsK.filter (fun d ↦ colour d == c)

private lemma of_length (l : List (List ℕ × List ℕ)) :
    (ofShapes l).length = l.length * 64 := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    unfold ofShapes at *
    rw [List.flatMap_cons,List.length_append,List.length_map,length_sites64,ih,List.length_cons]
    omega

def number : Colour → ℕ
  | (false,false,false) => 13248
  | (true,false,false) | (false,true,false) | (false,false,true) => 7872
  | (true,true,true) => 0
  | _ => 992

set_option maxRecDepth 55000 in
set_option maxHeartbeats 50000000 in
-- The 480 shortened translation orbits are counted on their actual list.
theorem census (c : Colour) : (catalogue c).length = number c := by
  rw [catalogue,List.length_append,of_length]
  rcases c with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem member {d : Desc} (hd : d ∈ book) : J d ∈ keys (catalogue (colour d)) := by
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,?_,rfl⟩)
  have h : d ∈ descsO ∨ d ∈ descsK := by
    simp only [book,List.mem_append,List.mem_filter] at hd
    tauto
  rw [catalogue,List.mem_append]
  rcases h with h|h
  · obtain ⟨s,hs,y,hy,rfl⟩ := mem_ofShapes h
    left
    obtain ⟨h₀,h₁,h₂⟩ := mem_sites64.mp hy
    refine List.mem_flatMap.mpr ⟨s,List.mem_filter.mpr
      ⟨hs,beq_iff_eq.mpr (colour_shift hs hy).symm⟩,List.mem_map.mpr ⟨y,hy,?_⟩⟩
    exact (shiftD_zero_coords y h₀ h₁ h₂ s).symm
  exact .inr (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr rfl⟩)

theorem same {d g : Desc} (hd : d ∈ book) (hg : g ∈ book) (h : compatible (J d, J g)) :
    colour d = colour g := by
  have hf (i : Fin 3) : flag i d = flag i g := by
    have he : Even (cutCount i (J d) + cutCount i (J g)) := h.2.2 i
    rw [Bool.eq_iff_iff,flag_iff (book_good hd).1,flag_iff (book_good hg).1]
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  rw [colour,hf,hf,hf]
  rfl

def sector (c : Colour) := keys (catalogue c) ×ˢ keys (catalogue c)

private theorem sum_bound {α : Type} (D : Finset α)
    (S : Colour → Finset α) (h : ∀ p ∈ D, ∃ c, p ∈ S c)
    (hc : ∀ c, (S c).card ≤ number c * number c) : D.card ≤ 364366848 := by
  classical
  have hi : D ⊆ Finset.univ.biUnion S := by
    intro p hp
    obtain ⟨c,ht⟩ := h p hp
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,ht⟩
  refine (Finset.card_le_card hi).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun c _ ↦ hc c).trans ?_))
  change (∑ c : Colour, number c * number c) ≤ 364366848
  decide +kernel

theorem count (D : Finset (Pattern × Pattern)) (h : ∀ p ∈ D, ∃ c, p ∈ sector c) :
    D.card ≤ 364366848 := by
  apply sum_bound D sector h
  intro c
  have hm : (keys (catalogue c)).card ≤ number c := by
    unfold keys
    exact (List.toFinset_card_le _).trans (by rw [List.length_map,census])
  rw [sector,Finset.card_product]
  exact Nat.mul_le_mul hm hm

end
end Aperanton.WilsonHaarContraction4D.OctagonAxis
