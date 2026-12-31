/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoDistinctNumbersOfUpdatesInAnOrderedPairOfWindingWilsonRows4D

/-!
# Both orientations of the surviving winding square in the signed balance

The diagonal, the four-link exchanges and full four-by-four predictions
are excluded before any new row is charged. The classification uses
the independently projected assignments, including cut compatibility.
-/

set_option autoImplicit false
set_option maxRecDepth 2600
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindWindow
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
open Aperanton.WilsonHaarContraction4D.DirectedRows (compatible)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (doubleRows double_swap)
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel)
open Aperanton.WilsonHaarContraction4D.SkewStripBound (window block remaining)
open Aperanton.WilsonHaarContraction4D.WholeSixCheck (band six mixedSix member)
open Aperanton.WilsonHaarContraction4D.HingeRows (cutoffs)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (leftover_iff)
open private in_six unique from Aperanton.TheDirectedSkewAndTwoFaceWilsonRowsWithTheHiddenHinge4D
open private listed from Aperanton.TheTwoSubtractionsOnTheSixStepWilsonRowsAgainstTheFullBand4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



def keep (m n : Pattern) : Prop :=
  m ≠ n ∧ labelDistance m n ≠ 4 ∧ compatible (m,n) ∧ (m,n) ∉ doubleRows

open scoped Classical in
def entries := (panel ×ˢ panel).filter fun p ↦ keep p.1 p.2

theorem reverse {m n : Pattern} (h : keep m n) : keep n m := by
  have he : labelDistance n m = labelDistance m n :=
    Finset.sum_congr rfl (fun _ _ ↦ Nat.dist_comm _ _)
  obtain ⟨hn,hd,⟨a,b,c⟩,hp⟩ := h
  refine ⟨hn.symm,fun e ↦ hd (he.symm.trans e),⟨b,a,fun i ↦ ?_⟩,fun hh ↦ hp (double_swap hh)⟩
  change Even (cutCount i n + cutCount i m)
  rw [add_comm]
  exact c i

theorem order {m n : Pattern} : (m,n) ∈ entries ↔ (n,m) ∈ entries := by
  classical
  rw [entries,Finset.mem_filter,Finset.mem_filter,Finset.mem_product,Finset.mem_product]
  exact ⟨fun h ↦ ⟨h.1.symm,reverse h.2⟩,fun h ↦ ⟨h.1.symm,reverse h.2⟩⟩

private lemma outside {m : Pattern} (h : m ∈ panel) : m ∉ skewRows ∧ m ∉ signedStrip := by
  rw [signedStrip_eq]
  exact ⟨fun hm ↦ (by decide : (4:ℕ) ≠ 3) (unique (f := 4) (g := 3) h hm),
    fun hm ↦ (by decide : (4:ℕ) ≠ 2) (unique (f := 4) (g := 2) h hm)⟩

private theorem disjoint_masks {α : Type} [DecidableEq α] (P K S : Finset α)
    (F : Finset (α × α)) (Q : α × α → Prop) [DecidablePred Q]
    (hd : ∀ x ∈ P, x ∉ K) (hf : F ⊆ K ×ˢ S) :
    Disjoint (P ×ˢ P) (F ∪ (F.filter Q).image Prod.swap ∪ K.offDiag ∪
      ((K ×ˢ S) ∪ (S ×ˢ K))) := by
  rw [Finset.disjoint_left]
  intro p hp he
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hp
  rcases Finset.mem_union.mp he with h|h
  · rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact hd _ hm (Finset.mem_product.mp (hf h)).1
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact hd _ hn (Finset.mem_product.mp (hf (Finset.mem_filter.mp hq).1)).1
    exact hd _ hm (Finset.mem_offDiag.mp h).1
  rcases Finset.mem_union.mp h with h|h
  · exact hd _ hm (Finset.mem_product.mp h).1
  exact hd _ hn (Finset.mem_product.mp h).2

theorem disjoint_old : Disjoint (panel ×ˢ panel) (directed ∪ skewRows.offDiag ∪ block) :=
  disjoint_masks panel skewRows signedStrip forwardSet
    (fun p ↦ HingeRows.hinge p.2 ∈ support p.1)
    (fun _ hm ↦ (outside hm).1) (Finset.filter_subset _ _)

private theorem diffs {α : Type} [DecidableEq α] (a d k b : Finset (α × α))
    (S : Finset α) (hd : Disjoint (S ×ˢ S) (d ∪ k ∪ b)) (m n : α)
    (hm : m ∈ S) (hn : n ∈ S) : (m,n) ∈ (((a \ d) \ k) \ b) ↔ (m,n) ∈ a := by
  have hp : (m,n) ∈ S ×ˢ S := by rw [Finset.mem_product]; exact ⟨hm,hn⟩
  have h : (m,n) ∉ d ∪ k ∪ b := Finset.disjoint_left.mp hd hp
  simp only [Finset.mem_union,not_or] at h
  rw [Finset.mem_sdiff,Finset.mem_sdiff,Finset.mem_sdiff]
  exact ⟨fun ha ↦ ha.1.1.1,fun ha ↦ ⟨⟨⟨ha,h.1.1⟩,h.1.2⟩,h.2⟩⟩

set_option maxRecDepth 6400 in
set_option maxHeartbeats 1000000 in
-- Use the actual asymmetric deletions before proving the residual symmetry.
theorem membership {m n : Pattern} (hm : m ∈ panel) (hn : n ∈ panel) :
    (m,n) ∈ window \ block ↔ keep m n := by
  classical
  have h₁ := in_six (f := 4) hm
  have h₂ := in_six (f := 4) hn
  have hmT := WholeSixCheck.band h₁
  have hnT := WholeSixCheck.band h₂
  have hmd := (member h₁).1
  have hnd := (member h₂).1
  have hh := (outside hm).2
  refine (diffs (sixUp contacts) directed skewRows.offDiag block panel
    disjoint_old m n hm hn).trans ?_
  have he : (m,n) ∈ mixedSix ↔ (m,n) ∈ sixUp contacts := by
    rw [mixedSix,Finset.mem_filter]
    exact and_iff_left (.inl h₁)
  refine he.symm.trans ((cutoffs h₁ h₂ (fun h ↦ hh h.1)).trans ((leftover_iff m n).trans ?_))
  constructor
  · intro h
    exact ⟨fun e ↦ h.1.1.1.2 ⟨listed h₁,e⟩,
      fun e ↦ h.1.2 ⟨⟨listed h₁,listed h₂⟩,e⟩,h.2.1,h.2.2.1⟩
  rintro ⟨hne,hd,hcomp,hnot⟩
  exact ⟨⟨⟨⟨⟨hmT,hnT⟩,fun h' ↦ hne h'.2⟩,(fun _ _ _ _ ↦ hcomp.2.1.2.2.2 hnd),
    fun _ _ _ _ ↦ hcomp.1.2.2.2 hmd⟩,fun h' ↦ hd h'.2⟩,hcomp,hnot,fun h ↦ hh h.1⟩

theorem exact_mask : entries = (window \ block) ∩ (panel ×ˢ panel) := by
  classical
  apply Finset.ext
  rintro ⟨m,n⟩
  simp only [entries,Finset.mem_filter,Finset.mem_inter,Finset.mem_product]
  refine ⟨fun h ↦ ⟨(membership h.1.1 h.1.2).mpr h.2,h.1⟩,
    fun h ↦ ⟨h.2,(membership h.2.1 h.2.2).mp h.1⟩⟩

end
end Aperanton.WilsonHaarContraction4D.WindWindow
