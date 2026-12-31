/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheRetainedWindingSquareAtThePolynomialWilsonEndpoint4D

/-!
# Read the winding axis and the private longitudinal bonds on the periodic slice

All tests are on positive links. The crossing code checks the actual
wrap in each descriptor, including a negative read through that wrap.
-/

set_option autoImplicit false
set_option maxRecDepth 5000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindCut
open Aperanton.WilsonHaarContraction4D.SkewDisplacement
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
open Aperanton.WilsonHaarContraction4D.HingeRows (skewRows directed forwardSet reverseSet)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn charge_mono)
open Aperanton.WilsonHaarContraction4D.Rooted (contacts square)
open Aperanton.WilsonHaarContraction4D.RepeatedRows (sixUp weight)
open Aperanton.WilsonHaarContraction4D.DisjointSkew (unpriced endpoint_of_remaining)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (signedStrip signedStrip_eq)
open Aperanton.WilsonHaarContraction4D.TouchingSix (reads delta)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (flag flag_iff)
open Aperanton.WilsonHaarContraction4D.WindWindow (keep)
open Aperanton.WalksByMovesOnTheTorus4D (mem_linksIn)
open private alignment from
  Aperanton.TwoIndependentPrefixesForEveryRelativeDisplacementOnTheFourSiteSkewWilsonRows4D
open private on_step six_degree from
  Aperanton.TheDistanceOfASixLinkWilsonSkewRowFromATouchingStrip4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



def axis (ms : List ℕ) : Fin 3 :=
  if ms.count 0 = 4 then 0 else if ms.count 2 = 4 then 1 else 2

def windShapes := shapesH.filter fun s ↦ s.2.length == 4

theorem shape {d : Desc} (hd : d ∈ sixAt 4) :
    (d.mvs,d.fr) ∈ windShapes := by
  obtain ⟨h,h'⟩ := List.mem_filter.mp hd
  obtain ⟨s,hs,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  exact List.mem_filter.mpr ⟨hs,h'⟩


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 48000000 in
-- This computation checks both the cut parity and the supplied free list, not only its size.
theorem flags :
    (sixAt 4).all (fun d ↦
      (flag (axis d.mvs) d &&
       (([0,1,2] : List (Fin 3)).all fun i ↦ !flag i d || i == axis d.mvs)) &&
       ((codesD d).filter (fun c ↦ c % 3 == (axis d.mvs).val) == tcodesD d)) = true := by
  decide +kernel

theorem parallel {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4)
    (h : keep (J d) (J g)) : axis d.mvs = axis g.mvs := by
  have hd' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp flags d hd)).1).1
  have hg' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp flags g hg)).1).2
  let i := axis d.mvs
  have he : Even (cutCount i (J d) + cutCount i (J g)) := h.2.2.1.2.2 i
  have ho : Odd (cutCount i (J d)) := (flag_iff (six_valid 4 d hd).1 i).mp hd'
  have ho' : Odd (cutCount i (J g)) := by
    rw [Nat.odd_iff] at ho ⊢
    rw [Nat.even_iff] at he
    omega
  have hi (j : Fin 3) : j ∈ ([0,1,2] : List (Fin 3)) := by fin_cases j <;> simp
  have hx := List.all_eq_true.mp hg' i (hi i)
  have hp := (flag_iff (six_valid 4 g hg).1 i).mpr ho'
  simp only [hp,Bool.not_true,Bool.false_or,beq_iff_eq] at hx
  exact hx

theorem longitudinal {d : Desc} (hd : d ∈ sixAt 4) {e : E} :
    e ∈ freeD d ↔ e ∈ support (J d) ∧ e.2 = axis d.mvs := by
  have ht := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp flags d hd)).2
  have he : lcode e % 3 = e.2.val := by
    unfold lcode
    have hh := e.2.isLt
    omega
  rw [freeD,mem_linksIn,← ht,List.mem_filter,he,beq_iff_eq,← Fin.ext_iff,support_J,
    List.mem_toFinset]
  have hs (h : e ∈ (walkD d).map Prod.fst) : lcode e ∈ codesD d := by
    have h' : lcode e ∈ ((walkD d).map Prod.fst).map lcode := List.mem_map.mpr ⟨e,h,rfl⟩
    rw [← map_lcode_walkD (six_valid 4 d hd).1]
    rw [List.map_map] at h'
    exact h'
  exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hs h.1,h.2⟩⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1800000 in
-- Convert both binary supports into the translated walk computation.
theorem distance {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4) :
    labelDistance (J d) (J g) = delta d.mvs (rel d g) := by
  let f : E → ℕ := fun e ↦ if e ∈ support (J g) then 0 else 2
  have h (e : E) : Nat.dist (J d e : ℕ) (J g e : ℕ) + (J d e : ℕ) =
      (J g e : ℕ) + if e ∈ support (J d) then f e else 0 := by
    rw [on_step d,on_step g]
    simp only [f,Nat.dist]
    split_ifs <;> decide
  have ht := Finset.sum_congr (rfl : (Finset.univ : Finset E) = Finset.univ) (fun e _ ↦ h e)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    show Finset.univ.filter (fun e ↦ e ∈ support (J d)) = support (J d) by ext; simp] at ht
  change labelDistance (J d) (J g) + labelDegree (J d) =
    labelDegree (J g) + ∑ e ∈ support (J d), f e at ht
  rw [six_degree hd,six_degree hg,add_comm 6] at ht
  have hh := Nat.add_right_cancel ht
  rw [hh,support_J,List.sum_toFinset f (nodup_links_walkD (six_valid 4 d hd).1),
    shifted,List.map_map]
  unfold delta
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  have hm : (bits (reads (rel d g))).testBit (lcode e) = true ↔
      trL (origin d) e ∈ support (J g) := by
    rw [bit,← alignment d]
    simp [reads,rel,trL]
  simp only [Function.comp_apply,f,hm]


theorem simple {d : Desc} (hd : d ∈ sixAt 4) : (loop d.mvs).Nodup := by
  have h := nodup_links_walkD (six_valid 4 d hd).1
  rw [shifted] at h
  exact h.of_map _

end
end Aperanton.WilsonHaarContraction4D.WindCut
