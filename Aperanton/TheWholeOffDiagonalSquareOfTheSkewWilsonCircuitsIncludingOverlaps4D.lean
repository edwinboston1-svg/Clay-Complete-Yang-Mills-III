/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoIndependentPrefixesForEveryRelativeDisplacementOnTheFourSiteSkewWilsonRows4D

/-!
# The whole off-diagonal square of the skew Wilson circuits

A row uses one relative coordinate per pattern. The repeated description
of a prediction never multiplies a cell. Remove the intersection of
this square with the retained domain and leave every other term in it.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SkewBound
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
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11


def tariff (ms : List ℕ) (r : Tag) : ℕ :=
  if r = (ms,0) then 0
  else if enough ms r 3 then 91865^2
  else if enough ms r 2 then 140311^2
  else if enough ms r 1 then 338610^2
  else 3000000000000

def tags : List Tag := skewShapes.flatMap fun s ↦
  sites64.map fun x ↦ (s.1,siteOf x.1 x.2.1 x.2.2)

set_option maxHeartbeats 140000000 in
-- Evaluate all skew shapes and relative translations on the side-four torus.
theorem table :
    skewShapes.all (fun s ↦ (tags.map (tariff s.1)).sum == 2808083063880) = true := by
  decide +kernel

private lemma available_tag (d : Desc) {g : Desc} (hg : g ∈ sixAt 3) : rel d g ∈ tags := by
  let x := origin g - origin d
  have h : siteOf (x 0).val (x 1).val (x 2).val = x := by
    funext i
    fin_cases i <;> simp [siteOf]
  have hs : ((x 0).val,(x 1).val,(x 2).val) ∈ sites64 :=
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (x 0).val_lt,List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr (x 1).val_lt,List.mem_map.mpr ⟨_,List.mem_range.mpr (x 2).val_lt,rfl⟩⟩⟩
  exact List.mem_flatMap.mpr ⟨_,picked hg,List.mem_map.mpr
    ⟨_,hs,Prod.ext rfl h⟩⟩

open private image_bound from
  Aperanton.TheWholeTranslatedSkewAndHingeTableForTheOrderedSixLinkWilsonPairs4D

private theorem cap_total {d : Desc} (hd : d ∈ sixAt 3) :
    (∑ z ∈ tags.toFinset, tariff d.mvs z) ≤ 2808083063880 := by
  have h := List.all_eq_true.mp table (d.mvs,d.fr) (picked hd)
  change ((tags.map (tariff d.mvs)).sum == 2808083063880) = true at h
  exact (image_bound _ _).trans (beq_iff_eq.mp h).le

local notation "R" => ((0.23527:ℝ) ^ 12 / 1000000000000)

theorem paid {d g : Desc} (hd : d ∈ sixAt 3) (hg : g ∈ sixAt 3)
    (hne : J d ≠ J g) :
    actualCell (J d) (J g) ≤ R * tariff d.mvs (rel d g) := by
  have he : rel d g ≠ (d.mvs,0) := by
    intro h
    exact hne (rel_inj d (show rel d d = rel d g by rw [h]; simp [rel]))
  have hs := (Finset.single_le_sum (s := tags.toFinset) (f := tariff d.mvs)
    (fun _ _ ↦ Nat.zero_le _) (List.mem_toFinset.mpr (available_tag d hg))).trans (cap_total hd)
  rw [tariff,ite_eq_right he] at hs ⊢
  by_cases h : enough d.mvs (rel d g) 3 = true
  · rw [ite_eq_left h]
    exact (charge_at hd hg (by decide) (by decide) h).trans (by norm_num [cap])
  rw [ite_eq_right h] at hs ⊢
  by_cases h₂ : enough d.mvs (rel d g) 2 = true
  · rw [ite_eq_left h₂]
    exact (charge_at hd hg (by decide) (by decide) h₂).trans (by norm_num [cap])
  rw [ite_eq_right h₂] at hs ⊢
  by_cases h₁ : enough d.mvs (rel d g) 1 = true
  · rw [ite_eq_left h₁]
    exact (charge_at hd hg (by decide) (by decide) h₁).trans (by norm_num [cap])
  rw [ite_eq_right h₁] at hs
  omega

private lemma descriptor {m : Pattern} (h : m ∈ skewRows) : ∃ d, d ∈ sixAt 3 ∧ J d = m :=
  List.mem_map.mp (List.mem_toFinset.mp h)

theorem row {m : Pattern} (hm : m ∈ skewRows) :
    (∑ n ∈ skewRows.erase m, actualCell m n) ≤ R * 2808083063880 := by
  classical
  obtain ⟨d,hd,rfl⟩ := descriptor hm
  let F := skewRows.erase (J d)
  have hg (n) (h : n ∈ F) : ∃ g, g ∈ sixAt 3 ∧ J g = n :=
    descriptor (Finset.mem_erase.mp h).2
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
  have ht : (∑ n ∈ F, tariff d.mvs (tag n)) ≤ 2808083063880 := by
    rw [← Finset.sum_image (f := tariff d.mvs) hin]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ ↦ Nat.zero_le _)).trans
      (cap_total hd)
  have hb (n) (h : n ∈ F) : actualCell (J d) n ≤ R * tariff d.mvs (tag n) := by
    have hne := (Finset.mem_erase.mp h).1
    have hp := paid hd (hg n h) (by rw [he n h]; exact hne.symm)
    rwa [he n h] at hp
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)

theorem price : chargeOn skewRows.offDiag < 0.000020675145 := by
  classical
  have hh := Finset.sum_le_sum (s := skewRows) (fun m hm ↦ row hm)
  rw [Finset.sum_const,SkewCensus.skew_card,nsmul_eq_mul] at hh
  unfold chargeOn
  have he : skewRows.offDiag = (skewRows ×ˢ skewRows).filter fun p ↦ p.2 ≠ p.1 := by
    ext p
    simp [Finset.mem_offDiag,ne_comm,and_assoc]
  rw [he,Finset.sum_filter,Finset.sum_product]
  refine lt_of_eq_of_lt ?_ (hh.trans_lt (by norm_num))
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.filter_ne',Finset.sum_filter]

def live := sixUp contacts \ directed
def stillOpen := weight (live \ skewRows.offDiag) (sixUp square)

private theorem trim {α : Type} [DecidableEq α] (s t : Finset α) :
    s \ (s ∩ t) = s \ t := by
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem ledger : unpriced =
    0.77745 * chargeOn (live ∩ skewRows.offDiag) + stillOpen := by
  have he : chargeOn (live \ skewRows.offDiag) + chargeOn (live ∩ skewRows.offDiag) =
      chargeOn live := by
    unfold chargeOn
    have hs : live ∩ skewRows.offDiag ⊆ live := Finset.inter_subset_left
    have hi := Finset.sum_sdiff hs
      (f := fun p ↦ actualCell p.1 p.2)
    rw [trim] at hi
    exact hi
  unfold stillOpen unpriced weight
  unfold live at *
  linarith only [he]

theorem endpoint_of_left (h : stillOpen ≤ 0.00026225966) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_remaining
  rw [ledger]
  have hp : chargeOn (live ∩ skewRows.offDiag) ≤ 0.000020675145 :=
    (charge_mono Finset.inter_subset_right).trans price.le
  linarith only [h,hp]

end
end Aperanton.WilsonHaarContraction4D.SkewBound
