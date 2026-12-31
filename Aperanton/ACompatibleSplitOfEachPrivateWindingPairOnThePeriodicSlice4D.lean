/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThePositiveLongitudinalBondsOfTheWindingWilsonRowsAndTheirCut4D

/-!
# A compatible choice on each side of a winding pair

First discard the links occurring on the opposite walk. Keep all
nonconflicting links on the left and the first half (rounded up)
of the others. The right update is then filtered against this exact
left choice including the action faces touching the periodic seams.
-/

set_option autoImplicit false
set_option maxRecDepth 5000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindSplit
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
open Aperanton.WilsonHaarContraction4D.WindCut (axis longitudinal simple parallel)
open Aperanton.WilsonHaarContraction4D.WindEnergy (coeff)
open Aperanton.WilsonHaarContraction4D.WindWindow (keep)
open Aperanton.WilsonHaarContraction4D.WindJoint (Choices)
open private alignment from
  Aperanton.TwoIndependentPrefixesForEveryRelativeDisplacementOnTheFourSiteSkewWilsonRows4D
open private in_six from Aperanton.TheDirectedSkewAndTwoFaceWilsonRowsWithTheHiddenHinge4D
open private outside from Aperanton.TheRetainedWindingSquareAtThePolynomialWilsonEndpoint4D
open Aperanton.WilsonHaarContraction4D.WholeSixCheck (mixedSix)
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel)
open Aperanton.WilsonHaarContraction4D.SkewStripBound (window block)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



def availableL (i : Fin 3) (x y : List E) : List E :=
  x.filter (fun e ↦ e.2 == i && !(bits y).testBit (lcode e))

def left (i : Fin 3) (x y : List E) : List E :=
  let a := availableL i x y
  let m := bits (availableL i y x)
  let hard := a.filter fun e ↦ !clear e m
  a.filter fun e ↦ clear e m ||
    (bits (hard.take ((hard.length+1)/2))).testBit (lcode e)

def right (i : Fin 3) (x y : List E) : List E :=
  (availableL i y x).filter fun e ↦ clear e (bits (left i x y))

def lifted (v : V) (l : List E) := l.toFinset.image (trL v)

theorem lift_card {l : List E} (v : V) (h : l.Nodup) : (lifted v l).card = l.length := by
  rw [lifted,Finset.card_image_of_injective _ (trL_injective _),List.toFinset_card_of_nodup h]

theorem local_link {l : List E} {v : V} {e : E} (h : e ∈ lifted v l) :
    trL (-v) e ∈ l := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  rw [show trL (-v) (trL v x) = x by simp [trL]]
  exact List.mem_toFinset.mp hx

theorem access {i : Fin 3} {x y : List E} {e : E} (h : e ∈ availableL i x y) :
    e ∈ x ∧ e.2 = i ∧ e ∉ y := by
  rw [availableL,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,h.2.1,fun hy ↦ by simpa [(bit y e).mpr hy] using h.2.2⟩

set_option maxHeartbeats 1250000 in
-- Check all action stars on both translated update sets.
theorem choice {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4) (hk : keep (J d) (J g)) :
    let i := axis d.mvs
    let x := loop d.mvs
    let y := reads (rel d g)
    let l := left i x y
    let r := right i x y
    Choices d g (lifted (origin d) l) (lifted (origin d) r) ∧ l.Nodup ∧ r.Nodup := by
  let i := axis d.mvs
  let x := loop d.mvs
  let y := reads (rel d g)
  let l := left i x y
  let r := right i x y
  have ha (e : E) (h : e ∈ lifted (origin d) l) :
      trL (-origin d) e ∈ x ∧ e.2 = i ∧ trL (-origin d) e ∉ y :=
    access (List.mem_filter.mp (local_link h)).1
  have hb (e : E) (h : e ∈ lifted (origin d) r) :
      trL (-origin d) e ∈ y ∧ e.2 = i ∧ trL (-origin d) e ∉ x :=
    access (List.mem_filter.mp (local_link h)).1
  have hx : x.Nodup := simple hd
  have hy : y.Nodup := (simple hg).map (trL_injective _)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,(hx.filter _).filter _,(hy.filter _).filter _⟩
  · intro e h
    exact (longitudinal hd).mpr ⟨(in_loop d e).mp (ha e h).1,(ha e h).2.1⟩
  · intro e h
    exact (longitudinal hg).mpr ⟨(alignment d g e).mp (hb e h).1,
      (hb e h).2.1.trans (parallel hd hg hk)⟩
  · exact fun e h he ↦ (ha e h).2.2 ((alignment d g e).mpr he)
  · exact fun e h he ↦ (hb e h).2.2 ((in_loop d e).mpr he)
  exact (SkewFrame.separated (origin d) l _ (lifted (origin d) r)
    (fun _ h ↦ local_link (Finset.mem_toList.mp h))
    (fun _ h ↦ (List.mem_filter.mp (local_link h)).2)).symm

private theorem partial_pair {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4)
    (hk : keep (J d) (J g)) {A B : Finset E} (h : Choices d g A B) :
    ¬ (A.card = 4 ∧ B.card = 4) := by
  classical
  rintro ⟨ha,hb⟩
  have hm : J d ∈ panel := List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)
  have hn : J g ∈ panel := List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,hg,rfl⟩)
  have h₁ := in_six (f := 4) hm
  have h₂ := in_six (f := 4) hn
  have hx := (WindWindow.membership hm hn).mpr hk
  rw [window,SkewBound.live,Finset.mem_sdiff,Finset.mem_sdiff,Finset.mem_sdiff] at hx
  have hy : (J d, J g) ∈ mixedSix := by
    rw [mixedSix,Finset.mem_filter]
    exact ⟨hx.1.1.1,.inl h₁⟩
  have hz := (HingeRows.cutoffs h₁ h₂ (fun hc ↦ (outside hm).2 hc.1)).mp hy
  have hu := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
  exact hk.2.2.2 (Finset.mem_filter.mpr ⟨hu,d,hd,g,hg,rfl,WindJoint.all_four hd hg h ha hb⟩)

def sizes (ms : List ℕ) (r : Tag) : ℕ × ℕ :=
  if axis ms ≠ axis r.1 ∨ r = (ms,0) then (4,4)
  else if delta ms r = 4 then (4,4)
  else ( (left (axis ms) (loop ms) (reads r)).length,
    (right (axis ms) (loop ms) (reads r)).length )

def trial (ms : List ℕ) (r : Tag) : ℕ :=
  let a := (sizes ms r).1
  let b := (sizes ms r).2
  if a = 4 ∧ b = 4 then 0
  else if a = 0 ∨ b = 0 then 10000000000000 else coeff a * coeff b

local notation "R" => ((0.23527:ℝ)^12 / 1000000000000)

set_option maxHeartbeats 1300000 in
-- Rewrite the ordered cost using both actual update cardinalities.
theorem paid {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4) (hk : keep (J d) (J g))
    (ht : trial d.mvs (rel d g) < 10000000000000) :
    actualCell (J d) (J g) ≤ R * ↑(trial d.mvs (rel d g)) := by
  obtain ⟨h,hL,hR⟩ := choice hd hg hk
  have hh := partial_pair hd hg hk h
  rw [lift_card _ hL,lift_card _ hR] at hh
  have he : ¬ (axis d.mvs ≠ axis (rel d g).1 ∨ rel d g = (d.mvs,0)) := by
    rintro (ha|ha)
    · exact ha (parallel hd hg hk)
    exact hk.1 (rel_inj d (show rel d d = rel d g by rw [ha]; simp [rel]))
  have hx : delta d.mvs (rel d g) ≠ 4 := by
    rw [← WindCut.distance hd hg]
    exact hk.2.1
  rw [trial,sizes,ite_eq_right he,ite_eq_right hx] at ht ⊢
  dsimp only at ht ⊢
  rw [ite_eq_right hh] at ht ⊢
  split
  · rename_i hzero
    rw [ite_eq_left hzero] at ht
    exact False.elim (lt_irrefl _ ht)
  rename_i hn
  rw [not_or] at hn
  have hv := WindJoint.pair hd hg h (by rw [lift_card _ hL]; exact Nat.pos_of_ne_zero hn.1)
    (by rw [lift_card _ hR]; exact Nat.pos_of_ne_zero hn.2)
  rw [lift_card _ hL,lift_card _ hR] at hv
  exact hv

end
end Aperanton.WilsonHaarContraction4D.WindSplit
