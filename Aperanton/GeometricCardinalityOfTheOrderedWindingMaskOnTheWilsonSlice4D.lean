/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EveryWindingTableOmissionIsAnEarlierWilsonDeletion4D

/-!
# Count actual ordered winding cells

Fix the absolute first row. Its relative tag map is injective on panel
keys, so a 1152-entry tag list is exactly its image with no duplicates.
The full four-by-four flag includes all and only the omitted pairs.
-/

set_option autoImplicit false
set_option maxRecDepth 520
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindCount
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
open Aperanton.WilsonHaarContraction4D.WholeSixCheck (mixedSix six nodup_six)
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel panel_size)
open Aperanton.WilsonHaarContraction4D.SkewStripBound (window block)
open Aperanton.WilsonHaarContraction4D.WindSplit
  (left right sizes lifted availableL choice lift_card)
open Aperanton.WilsonHaarContraction4D.WindTable (tags counts row_count available_tag)
open Aperanton.WilsonHaarContraction4D.WindWindow (entries)
open Aperanton.WilsonHaarContraction4D.WindTable (requests evenSplit)
open Aperanton.WilsonHaarContraction4D.WindUndo (exact_test)
open private unique from
  Aperanton.TheTotalChargeOfTheWindingPairsLeftInTheWilsonWindow4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11




set_option maxRecDepth 35000 in
private theorem tag_count : tags.length = 1152 := by decide +kernel

private theorem no_repeats {α : Type} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.toFinset_cons,List.length_cons] at h
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha] at h
      have hh := List.toFinset_card_le l
      omega
    rw [Finset.card_insert_of_notMem ha] at h
    exact List.nodup_cons.mpr ⟨fun he ↦ ha (List.mem_toFinset.mpr he),ih (by omega)⟩

theorem counting (d : Desc) (g : Pattern → Desc)
    (hg : ∀ n ∈ panel, g n ∈ sixAt 4) (he : ∀ n ∈ panel, J (g n) = n)
    (f : Tag → ℕ) :
    (∑ n ∈ panel, f (rel d (g n))) = (tags.map f).sum := by
  classical
  let t := fun n ↦ rel d (g n)
  have hin : Set.InjOn t (↑panel : Set Pattern) := by
    intro n hn n' hn' h
    exact (he n hn).symm.trans ((rel_inj d h).trans (he n' hn'))
  have hs : panel.image t ⊆ tags.toFinset := by
    intro j hj
    obtain ⟨n,h,rfl⟩ := Finset.mem_image.mp hj
    exact List.mem_toFinset.mpr (available_tag d (hg n h))
  have hc : (panel.image t).card = tags.length := by
    rw [Finset.card_image_iff.mpr hin,panel_size,tag_count]
  have h₁ := Finset.eq_of_subset_of_card_le hs ((List.toFinset_card_le tags).trans hc.ge)
  have h₂ := no_repeats tags (by rw [← h₁]; exact hc)
  rw [← Finset.sum_image (f := f) hin,h₁,List.sum_toFinset _ h₂]

private lemma complement_count {α : Type} (a : α → ℕ × ℕ) (l : List α) :
    (l.map (fun x ↦ if a x ≠ (4,4) then 1 else 0)).sum +
      (l.map a).count (4,4) = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : a x = (4,4)
    · rw [List.map_cons,List.map_cons,List.length_cons,List.sum_cons,h,
        List.count_cons_self,ite_eq_right (not_not.mpr rfl)]
      omega
    rw [List.map_cons,List.map_cons,List.length_cons,List.sum_cons,List.count_cons_of_ne h,
      ite_eq_left h]
    omega

open scoped Classical in
theorem row {d : Desc} (hd : d ∈ sixAt 4) :
    (∑ n ∈ panel, if keep (J d) n then 1 else 0) =
      (if evenSplit d.mvs then 220 else 216 : ℕ) := by
  classical
  have hg (n) (h : n ∈ panel) : ∃ g, g ∈ sixAt 4 ∧ J g = n :=
    List.mem_map.mp (List.mem_toFinset.mp h)
  let _ : Nonempty Desc := ⟨d⟩
  choose! g hg he using hg
  let f : Tag → ℕ := fun t ↦ if sizes d.mvs t ≠ (4,4) then 1 else 0
  have ht (n) (h : n ∈ panel) :
      (if keep (J d) n then 1 else 0 : ℕ) = f (rel d (g n)) := by
    have hh := exact_test hd (hg n h)
    rw [he n h] at hh
    simp only [f,hh]
  rw [Finset.sum_congr rfl ht,counting d g hg he f]
  have h := complement_count (sizes d.mvs) tags
  rw [tag_count] at h
  change (tags.map f).sum + _ = _ at h
  have hc := congrArg (fun l : List ℕ ↦ l.getD 6 0) (row_count hd)
  by_cases ha : evenSplit d.mvs = true
  · rw [counts,ite_eq_left ha] at hc
    change (tags.map (sizes d.mvs)).count (4,4) = 932 at hc
    rw [ite_eq_left ha]
    omega
  rw [counts,ite_eq_right ha] at hc
  change (tags.map (sizes d.mvs)).count (4,4) = 936 at hc
  rw [ite_eq_right ha]
  omega

set_option maxRecDepth 35000 in
set_option maxHeartbeats 1500000 in
-- Sum over every absolute source descriptor and shape.
private theorem all_counts :
    ((sixAt 4).map (fun d ↦ if evenSplit d.mvs then 220 else 216)).sum = 250368 := by
  decide +kernel

private theorem total_of_rows {α β : Type} [DecidableEq β] (l : List α)
    (k : α → β) (p : β × β → Prop) [DecidablePred p] (c : α → ℕ) (z : ℕ)
    (hn : (l.map k).Nodup)
    (h : ∀ d ∈ l, (∑ n ∈ (l.map k).toFinset, if p (k d, n) then 1 else 0) = c d)
    (ht : (l.map c).sum = z) :
    (((l.map k).toFinset ×ˢ (l.map k).toFinset).filter p).card = z := by
  let f (m : β) := ∑ n ∈ (l.map k).toFinset, if p (m, n) then 1 else 0
  have hh (s : Finset (β × β)) : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
  rw [hh,Finset.sum_filter,Finset.sum_product]
  change (∑ m ∈ (l.map k).toFinset, f m) = _
  rw [List.sum_toFinset f hn,List.map_map,← ht]
  exact congrArg List.sum (List.map_congr_left h)

theorem total : entries.card = 250368 := by
  classical
  exact total_of_rows (sixAt 4) J (fun p ↦ keep p.1 p.2)
    (fun d ↦ if evenSplit d.mvs then 220 else 216) 250368 unique (fun _ h ↦ row h) all_counts

end
end Aperanton.WilsonHaarContraction4D.WindCount
