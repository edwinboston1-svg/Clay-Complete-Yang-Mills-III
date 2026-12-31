/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SimultaneousRefreshmentOfTheFreePairOnAContactingWilsonStrip4D

/-!
# Four displacement tables for the skew and strip overlaps
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.TouchingPrice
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
open Aperanton.WilsonHaarContraction4D.TouchingSix (apartB apart delta distance)
open Aperanton.WilsonHaarContraction4D.ContactPrefix (possible)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11


def keep (k s : Pattern) : Prop :=
  ¬ Disjoint (support k) (support s) ∧ labelDistance k s ≠ 4

open scoped Classical in
def touch := (skewRows ×ˢ signedStrip).filter fun p ↦ keep p.1 p.2

def tariff (ms : List ℕ) (r : Tag) : ℕ :=
  if apartB ms r then 0
  else if delta ms r = 4 then 0
  else if possible ms r 3 then 91865
  else if possible ms r 2 then 140311
  else if possible ms r 1 then 338610
  else 1000000000

def stripShapes := shapesH.filter fun s ↦ s.2.length == 2

private theorem from_strip {d : Desc} (hd : d ∈ sixAt 2) :
    (d.mvs,d.fr) ∈ stripShapes := by
  obtain ⟨h,h'⟩ := List.mem_filter.mp hd
  obtain ⟨s,hs,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  exact List.mem_filter.mpr ⟨hs,h'⟩

def tags : List Tag := stripShapes.flatMap fun s ↦
  sites64.map fun x ↦ (s.1,siteOf x.1 x.2.1 x.2.2)

set_option maxHeartbeats 310000000 in
-- Evaluate all skew shapes and relative translations on the side-four torus.
theorem table :
    skewShapes.all (fun s ↦ (tags.map (tariff s.1)).sum == 27945846) = true := by
  decide +kernel

private lemma available_tag (d : Desc) {g : Desc} (hg : g ∈ sixAt 2) : rel d g ∈ tags := by
  let x := origin g - origin d
  have h : siteOf (x 0).val (x 1).val (x 2).val = x := by
    funext i
    fin_cases i <;> simp [siteOf]
  have hs : ((x 0).val,(x 1).val,(x 2).val) ∈ sites64 :=
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (x 0).val_lt,List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr (x 1).val_lt,List.mem_map.mpr ⟨_,List.mem_range.mpr (x 2).val_lt,rfl⟩⟩⟩
  exact List.mem_flatMap.mpr ⟨_,from_strip hg,List.mem_map.mpr
    ⟨_,hs,Prod.ext rfl h⟩⟩

open private image_bound from
  Aperanton.TheWholeTranslatedSkewAndHingeTableForTheOrderedSixLinkWilsonPairs4D

private theorem cap_total {d : Desc} (hd : d ∈ sixAt 3) :
    (∑ z ∈ tags.toFinset, tariff d.mvs z) ≤ 27945846 := by
  have h := List.all_eq_true.mp table (d.mvs,d.fr) (picked hd)
  change ((tags.map (tariff d.mvs)).sum == 27945846) = true at h
  exact (image_bound _ _).trans (beq_iff_eq.mp h).le

local notation "R" => ((0.23527:ℝ) ^ 12 * 0.28012 / 1000000)

theorem paid {d g : Desc} (hd : d ∈ sixAt 3) (hg : g ∈ sixAt 2)
    (hn : keep (J d) (J g)) :
    actualCell (J d) (J g) ≤ R * tariff d.mvs (rel d g) := by
  have he : ¬ apartB d.mvs (rel d g) = true := fun h ↦ hn.1 (apart h)
  have he' : delta d.mvs (rel d g) ≠ 4 := by rw [← distance hd hg]; exact hn.2
  have hs := (Finset.single_le_sum (s := tags.toFinset) (f := tariff d.mvs)
    (fun _ _ ↦ Nat.zero_le _) (List.mem_toFinset.mpr (available_tag d hg))).trans (cap_total hd)
  rw [tariff,ite_eq_right he,ite_eq_right he'] at hs ⊢
  by_cases h : possible d.mvs (rel d g) 3 = true
  · rw [ite_eq_left h]
    exact (ContactPrefix.charge_at hd hg (by decide) (by decide) h).trans (by norm_num [cap])
  rw [ite_eq_right h] at hs ⊢
  by_cases h₂ : possible d.mvs (rel d g) 2 = true
  · rw [ite_eq_left h₂]
    exact (ContactPrefix.charge_at hd hg (by decide) (by decide) h₂).trans (by norm_num [cap])
  rw [ite_eq_right h₂] at hs ⊢
  by_cases h₁ : possible d.mvs (rel d g) 1 = true
  · rw [ite_eq_left h₁]
    exact (ContactPrefix.charge_at hd hg (by decide) (by decide) h₁).trans (by norm_num [cap])
  rw [ite_eq_right h₁] at hs
  omega

private lemma descriptor {m : Pattern} (h : m ∈ skewRows) : ∃ d, d ∈ sixAt 3 ∧ J d = m :=
  List.mem_map.mp (List.mem_toFinset.mp h)

open scoped Classical in
theorem row {m : Pattern} (hm : m ∈ skewRows) :
    (∑ n ∈ signedStrip, if keep m n then actualCell m n else 0) ≤ R * 27945846 := by
  classical
  obtain ⟨d,hd,rfl⟩ := descriptor hm
  let F := signedStrip
  have hg (n) (h : n ∈ F) : ∃ g, g ∈ sixAt 2 ∧ J g = n := by
    unfold F at h
    rw [signedStrip_eq] at h
    exact List.mem_map.mp (List.mem_toFinset.mp h)
  let _ : Nonempty Desc := ⟨d⟩
  choose! g hg he using hg
  let tag := fun n ↦ rel d (g n)
  have hin : Set.InjOn tag (↑F : Set Pattern) := by
    intro n hn n' hn' h
    exact (he n hn).symm.trans ((rel_inj d h).trans (he n' hn'))
  have hn : F.image tag ⊆ tags.toFinset := by
    intro t ht
    obtain ⟨n,h,rfl⟩ := Finset.mem_image.mp ht
    exact List.mem_toFinset.mpr (available_tag d (hg n h))
  have ht : (∑ n ∈ F, tariff d.mvs (tag n)) ≤ 27945846 := by
    rw [← Finset.sum_image (f := tariff d.mvs) hin]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ ↦ Nat.zero_le _)).trans
      (cap_total hd)
  have hb (n) (h : n ∈ F) : (if keep (J d) n then actualCell (J d) n else 0) ≤
      R * tariff d.mvs (tag n) := by
    split
    swap
    · positivity
    rename_i hne
    have hp := paid hd (hg n h) (by rw [he n h]; exact hne)
    rwa [he n h] at hp
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)

theorem forward : chargeOn touch < 0.0000576368151 := by
  classical
  have hh := Finset.sum_le_sum (s := skewRows) (fun m hm ↦ row hm)
  rw [Finset.sum_const,SkewCensus.skew_card,nsmul_eq_mul] at hh
  rw [chargeOn,touch,Finset.sum_filter,Finset.sum_product]
  exact hh.trans_lt (by norm_num)

end
end Aperanton.WilsonHaarContraction4D.TouchingPrice
