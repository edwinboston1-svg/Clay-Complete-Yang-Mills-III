/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SixCertifiedUpdateSizesOnTheTranslatedWilsonWindingSquare4D

/-!
# Charge all compatible winding pairs in the retained ordered window

Sum first over the second assignment using injection into translated
tags. Then sum over the duplicate-free absolute descriptors. The
deep square carries coefficient one throughout.
-/

set_option autoImplicit false
set_option maxRecDepth 5000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindBalance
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
open Aperanton.WilsonHaarContraction4D.WindSplit (trial)
open Aperanton.WilsonHaarContraction4D.WindWindow (keep entries exact_mask)
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel)
open Aperanton.WilsonHaarContraction4D.WindTable (available_tag cap_total quota tags funded totals)
open Aperanton.WilsonHaarContraction4D.SkewStripBound (window block remaining endpoint_of_balance)
open private trim from Aperanton.TheWholeOffDiagonalSquareOfTheSkewWilsonCircuitsIncludingOverlaps4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



local notation "R" => ((0.23527:ℝ)^12 / 1000000000000)

open scoped Classical in
theorem row {d : Desc} (hd : d ∈ sixAt 4) :
    (∑ n ∈ panel, if keep (J d) n then actualCell (J d) n else 0) ≤ R * ↑(quota d.mvs) := by
  classical
  let F := panel
  have hg (n) (h : n ∈ F) : ∃ g, g ∈ sixAt 4 ∧ J g = n :=
    List.mem_map.mp (List.mem_toFinset.mp h)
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
  have ht : (∑ n ∈ F, trial d.mvs (tag n)) ≤ quota d.mvs := by
    rw [← Finset.sum_image (f := trial d.mvs) hin]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ ↦ Nat.zero_le _)).trans
      (cap_total hd)
  have hb (n) (h : n ∈ F) : (if keep (J d) n then actualCell (J d) n else 0) ≤
      R * trial d.mvs (tag n) := by
    split
    swap
    · positivity
    rename_i hne
    have hp := funded hd (hg n h) (by rw [he n h]; exact hne)
    rwa [he n h] at hp
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)


private lemma unique : ((sixAt 4).map J).Nodup := by
  have ht := WholeSixCheck.nodup_six
  have hs : List.Sublist (sixAt 4) descsH := List.filter_sublist
  exact ht.sublist (hs.map _)

theorem charge : chargeOn entries < 0.000070184764 := by
  classical
  let f (m : Pattern) := ∑ n ∈ panel, if keep m n then actualCell m n else 0
  have eq : chargeOn entries = ((sixAt 4).map (fun d ↦ f (J d))).sum := by
    rw [chargeOn,entries,Finset.sum_filter,Finset.sum_product]
    change (∑ m ∈ ((sixAt 4).map J).toFinset, f m) = _
    rw [List.sum_toFinset f unique]
    simp only [List.map_map,Function.comp_def]
  rw [eq]
  have nod : (sixAt 4).Nodup := unique.of_map _
  rw [← List.sum_toFinset (fun d : Desc ↦ f (J d)) nod]
  refine (Finset.sum_le_sum (s := (sixAt 4).toFinset)
    (fun d h ↦ row (List.mem_toFinset.mp h))).trans_lt ?_
  rw [← Finset.mul_sum,← Nat.cast_sum,List.sum_toFinset _ nod,totals.1]
  norm_num

def rest := weight ((window \ block) \ (panel ×ˢ panel)) (sixUp square)

theorem exact_price : remaining = 0.77745 * chargeOn entries + rest := by
  have he : chargeOn ((window \ block) \ (panel ×ˢ panel)) + chargeOn entries =
      chargeOn (window \ block) := by
    rw [exact_mask]
    have hs : (window \ block) ∩ (panel ×ˢ panel) ⊆ window \ block := Finset.inter_subset_left
    have hi := Finset.sum_sdiff hs (f := fun p ↦ actualCell p.1 p.2)
    rw [trim] at hi
    exact hi
  unfold remaining rest weight
  linarith only [he]

theorem endpoint_of_rest (h : rest ≤ 0.000118075025) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_balance
  rw [exact_price]
  linarith only [charge,h]

end
end Aperanton.WilsonHaarContraction4D.WindBalance
