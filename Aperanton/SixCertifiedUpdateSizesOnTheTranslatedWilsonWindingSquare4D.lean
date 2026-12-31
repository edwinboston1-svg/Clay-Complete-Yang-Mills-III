/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ACompatibleSplitOfEachPrivateWindingPairOnThePeriodicSlice4D

/-!
# Count compatible private updates by movement word and relative origin

The price is zero on skipped tags. Failed coverage in either slot
would add ten trillion units in one row. The per-word sum is smaller.
Counts are for the translated table used to majorize the ordered cells.
-/

set_option autoImplicit false
set_option maxRecDepth 5000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindTable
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
open Aperanton.WilsonHaarContraction4D.WindCut (windShapes)
open Aperanton.WilsonHaarContraction4D.WindSplit (trial sizes)
open Aperanton.WilsonHaarContraction4D.WindWindow (keep)
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



def tags : List Tag := windShapes.flatMap fun s ↦
  sites64.map fun x ↦ (s.1,siteOf x.1 x.2.1 x.2.2)


def evenSplit (ms : List ℕ) : Bool :=
  [[0,0,2,0,0,3],[0,0,4,0,0,5],[0,2,2,1,2,2],
   [0,4,4,1,4,4],[2,2,4,2,2,5],[2,4,4,3,4,4]].contains ms

def quota (ms : List ℕ) : ℕ := if evenSplit ms then 1540049829004 else 2407456304332

def requests (ms : List ℕ) : List ℕ :=
  let l := tags.map (sizes ms)
  [(1,1),(2,1),(2,2),(3,2),(3,3),(4,3),(4,4)].map fun k ↦ l.count k

def counts (ms : List ℕ) : List ℕ :=
  if evenSplit ms then [2,28,28,36,42,84,932] else [18,14,28,24,60,72,936]

def check (s : List ℕ × List ℕ) : Bool :=
  ((tags.map (trial s.1)).sum == quota s.1) && (requests s.1 == counts s.1)

private def part0 : List (List ℕ × List ℕ) :=
  [([0, 0, 0, 2, 0, 3], [0, 1, 2, 4]),
   ([0, 0, 0, 3, 0, 2], [0, 1, 2, 4]),
   ([0, 0, 0, 4, 0, 5], [0, 1, 2, 4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 90000000 in
-- Kernel reduction over three shapes and all second-walk tags.
private theorem check0 : part0.all check = true := by decide +kernel

private def part1 : List (List ℕ × List ℕ) :=
  [([0, 0, 0, 5, 0, 4], [0, 1, 2, 4]),
   ([0, 0, 2, 0, 0, 3], [0, 1, 3, 4]),
   ([0, 0, 4, 0, 0, 5], [0, 1, 3, 4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 90000000 in
-- Kernel reduction over three shapes and all second-walk tags.
private theorem check1 : part1.all check = true := by decide +kernel

private def part2 : List (List ℕ × List ℕ) :=
  [([0, 2, 1, 2, 2, 2], [1, 3, 4, 5]),
   ([0, 2, 2, 1, 2, 2], [1, 2, 4, 5]),
   ([0, 2, 2, 2, 1, 2], [1, 2, 3, 5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 90000000 in
-- Kernel reduction over three shapes and all second-walk tags.
private theorem check2 : part2.all check = true := by decide +kernel

private def part3 : List (List ℕ × List ℕ) :=
  [([0, 4, 1, 4, 4, 4], [1, 3, 4, 5]),
   ([0, 4, 4, 1, 4, 4], [1, 2, 4, 5]),
   ([0, 4, 4, 4, 1, 4], [1, 2, 3, 5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 90000000 in
-- Kernel reduction over three shapes and all second-walk tags.
private theorem check3 : part3.all check = true := by decide +kernel

private def part4 : List (List ℕ × List ℕ) :=
  [([2, 2, 2, 4, 2, 5], [0, 1, 2, 4]),
   ([2, 2, 2, 5, 2, 4], [0, 1, 2, 4]),
   ([2, 2, 4, 2, 2, 5], [0, 1, 3, 4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 90000000 in
-- Kernel reduction over three shapes and all second-walk tags.
private theorem check4 : part4.all check = true := by decide +kernel

private def part5 : List (List ℕ × List ℕ) :=
  [([2, 4, 3, 4, 4, 4], [1, 3, 4, 5]),
   ([2, 4, 4, 3, 4, 4], [1, 2, 4, 5]),
   ([2, 4, 4, 4, 3, 4], [1, 2, 3, 5])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 90000000 in
-- Kernel reduction over three shapes and all second-walk tags.
private theorem check5 : part5.all check = true := by decide +kernel

theorem table : windShapes.all check = true := by
  have hh : windShapes = part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 := by decide +kernel
  rw [hh]
  simp only [List.all_append,check0,check1,check2,check3,check4,check5,Bool.and_self]

theorem row_count {d : Desc} (hd : d ∈ sixAt 4) : requests d.mvs = counts d.mvs :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp table _ (WindCut.shape hd))).2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
-- Absolute row descriptors, including the 64 translations of every shape.
theorem totals :
    ((sixAt 4).map fun d ↦ quota d.mvs).sum = 2440305576064512 ∧
      ([0,1,2,3,4,5].map fun j ↦
        ((sixAt 4).map fun d ↦ (counts d.mvs).getD j 0).sum) =
          [14592,21504,32256,32256,62208,87552] := by
  decide +kernel

theorem available_tag (d : Desc) {g : Desc} (hg : g ∈ sixAt 4) : rel d g ∈ tags := by
  let x := origin g - origin d
  have h : siteOf (x 0).val (x 1).val (x 2).val = x := by
    funext i
    fin_cases i <;> simp [siteOf]
  have hs : ((x 0).val,(x 1).val,(x 2).val) ∈ sites64 :=
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (x 0).val_lt,List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr (x 1).val_lt,List.mem_map.mpr ⟨_,List.mem_range.mpr (x 2).val_lt,rfl⟩⟩⟩
  exact List.mem_flatMap.mpr ⟨_,WindCut.shape hg,List.mem_map.mpr
    ⟨_,hs,Prod.ext rfl h⟩⟩

open private image_bound from
  Aperanton.TheWholeTranslatedSkewAndHingeTableForTheOrderedSixLinkWilsonPairs4D


theorem cap_total {d : Desc} (hd : d ∈ sixAt 4) :
    (∑ z ∈ tags.toFinset, trial d.mvs z) ≤ quota d.mvs := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp table _ (WindCut.shape hd))).1
  change ((tags.map (trial d.mvs)).sum == quota d.mvs) = true at h
  exact (image_bound _ _).trans (beq_iff_eq.mp h).le

theorem funded {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4) (hk : keep (J d) (J g)) :
    actualCell (J d) (J g) ≤ ((0.23527:ℝ)^12 / 1000000000000) * ↑(trial d.mvs (rel d g)) := by
  apply WindSplit.paid hd hg hk
  have hh := (Finset.single_le_sum (s := tags.toFinset) (f := trial d.mvs)
    (fun _ _ ↦ Nat.zero_le _) (List.mem_toFinset.mpr (available_tag d hg))).trans (cap_total hd)
  exact hh.trans_lt (by unfold quota; split <;> decide)

end
end Aperanton.WilsonHaarContraction4D.WindTable
