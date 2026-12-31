/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GeometricCardinalityOfTheOrderedWindingMaskOnTheWilsonSlice4D

/-!
# Identify the listed six-step contacts outside the winding square

The old hinge deletion was directional. Recover the compatibility test
only in the original order. A listed winding row cannot be paired with
a nonwinding listed six-step row.
-/

set_option autoImplicit false
set_option maxRecDepth 520
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindBand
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
open Aperanton.WilsonHaarContraction4D.WindUndo (cut)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (leftover_iff)
open Aperanton.WilsonHaarContraction4D.HingeRows (cutoffs)
open private cuts in_six from Aperanton.TheDirectedSkewAndTwoFaceWilsonRowsWithTheHiddenHinge4D
open private listed from Aperanton.TheTwoSubtractionsOnTheSixStepWilsonRowsAgainstTheFullBand4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11




def uncharged := (window \ block) \ (panel ×ˢ panel)

theorem split_six {m : Pattern} (hm : m ∈ six) :
    m ∈ signedStrip ∨ m ∈ skewRows ∨ m ∈ panel := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hl := List.all_eq_true.mp descsH_shape d hd
  have hh (i : ℕ) (he : (d.fr.length == i) = true) : J d ∈ keys (sixAt i) :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,he⟩,rfl⟩)
  simp only [Bool.and_eq_true,Bool.or_eq_true] at hl
  rw [signedStrip_eq]
  rcases hl.2 with h|h|h
  · exact .inl (hh 2 h)
  · exact .inr (.inl (hh 3 h))
  exact .inr (.inr (hh 4 h))

theorem cut_odd {m : Pattern} (hm : m ∈ panel) : ∃ i, Odd (cutCount i m) := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact ⟨axis d.mvs,(cut hd _).mpr rfl⟩

theorem cut_even {m : Pattern} (hm : m ∈ signedStrip ∨ m ∈ skewRows) (i : Fin 3) :
    Even (cutCount i m) := by
  rcases hm with h|h
  · rw [signedStrip_eq] at h
    exact cuts (f := 2) h (.inl rfl) i
  exact cuts (f := 3) h (.inr rfl) i

private lemma different {m n : Pattern} (hm : m ∈ panel) (hn : n ∈ signedStrip ∨ n ∈ skewRows)
    (h : ∀ i, Even (cutCount i m + cutCount i n)) : False := by
  obtain ⟨i,ho⟩ := cut_odd hm
  have he := cut_even hn i
  have he' := h i
  rw [Nat.odd_iff] at ho
  rw [Nat.even_iff] at he he'
  omega

private theorem remove_double {α : Type} [DecidableEq α] (S K P : Finset α)
    {m n : α} (hp : (m, n) ∉ P ×ˢ P)
    (hb : (m, n) ∉ (K ×ˢ S) ∪ (S ×ˢ K)) (ho : (m, n) ∉ K.offDiag)
    (hn : m ≠ n) (hs : ¬ (m ∈ S ∧ n ∈ S)) :
    (m ∈ S ∨ m ∈ K ∨ m ∈ P) → (n ∈ S ∨ n ∈ K ∨ n ∈ P) →
      ((m ∈ S ∨ m ∈ K) ∧ n ∈ P) ∨ (m ∈ P ∧ (n ∈ S ∨ n ∈ K)) := by
  simp only [Finset.mem_product,Finset.mem_union,Finset.mem_offDiag] at hp hb ho
  tauto

set_option maxHeartbeats 410000 in
-- Trace membership through the nested directed deletions.
theorem strip_only {m n : Pattern} (hm : m ∈ six) (hn : n ∈ six)
    (h : (m, n) ∈ uncharged) : m ∈ signedStrip ∧ n ∈ signedStrip := by
  classical
  by_contra hs
  obtain ⟨h,hp⟩ := Finset.mem_sdiff.mp h
  obtain ⟨h,hb⟩ := Finset.mem_sdiff.mp h
  obtain ⟨h,ho⟩ := Finset.mem_sdiff.mp h
  have ht : (m, n) ∈ mixedSix :=
    Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,.inl hm⟩
  have he := (leftover_iff m n).mp ((cutoffs hm hn hs).mp ht)
  have hne : m ≠ n := fun h' ↦ he.1.1.1.2 ⟨listed hm,h'⟩
  have heven : ∀ i, Even (cutCount i m + cutCount i n) := he.2.1.2.2
  have hy := remove_double signedStrip skewRows panel (m := m) (n := n)
    hp hb ho hne hs (split_six hm) (split_six hn)
  rcases hy with ⟨a,b⟩|⟨a,b⟩
  · exact different b a (fun i ↦ by rw [add_comm]; exact heven i)
  exact different a b heven

theorem exact_six :
    uncharged ∩ (six ×ˢ six) = uncharged ∩ (signedStrip ×ˢ signedStrip) := by
  classical
  have hsub : signedStrip ⊆ six := by
    rw [signedStrip_eq]
    exact fun _ hm ↦ in_six (f := 2) hm
  ext ⟨m,n⟩
  simp only [Finset.mem_inter,Finset.mem_product]
  exact ⟨fun h ↦ ⟨h.1,strip_only h.2.1 h.2.2 h.1⟩,
    fun h ↦ ⟨h.1,hsub h.2.1,hsub h.2.2⟩⟩

end
end Aperanton.WilsonHaarContraction4D.WindBand
