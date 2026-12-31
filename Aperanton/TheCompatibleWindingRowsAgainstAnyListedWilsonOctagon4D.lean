/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SimultaneousFourLinkPredictionsForSixAndEightStepWilsonContacts4D

/-!
# Only one axis of winding rows can contribute to a fixed column
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindColumn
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
open Aperanton.WilsonHaarContraction4D.WindEnergy (coeff)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (separated doubleRows)
open private fits from Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.LengthsSixAndEightPaid4D (descsK spec_of_mem_descsK length_descsK
  spec_of_mem_filter)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel panel_size)
open Aperanton.WilsonHaarContraction4D.DirectedRows (compatible)
open private required from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open Aperanton.WilsonHaarContraction4D.WindOct (book admits)
open Aperanton.WilsonHaarContraction4D.WindCut (axis)
open Aperanton.WilsonHaarContraction4D.WindUndo (cut)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



def direction (i : Fin 3) := (sixAt 4).filter (fun d ↦ axis d.mvs == i)

set_option maxRecDepth 44000 in
set_option maxHeartbeats 18000000 in
-- The three classes include all translations, including periodic seam crossings.
theorem direction_count (i : Fin 3) : (direction i).length = 384 := by
  fin_cases i <;> decide +kernel

theorem one_axis {d e : Desc} (hd : d ∈ sixAt 4) (he : e ∈ sixAt 4) {n : Pattern}
    (ha : compatible (J d, n)) (hb : compatible (J e, n)) : axis d.mvs = axis e.mvs := by
  let i := axis d.mvs
  have h₁ : Even (cutCount i (J d) + cutCount i n) := ha.2.2 i
  have h₂ : Even (cutCount i (J e) + cutCount i n) := hb.2.2 i
  have ho := (cut hd i).mpr rfl
  apply (cut he i).mp
  rw [Nat.even_iff] at h₁ h₂
  rw [Nat.odd_iff] at ho ⊢
  omega

open scoped Classical in
def column (n : Pattern) := panel.filter fun m ↦ compatible (m, n)

theorem size (n : Pattern) : (column n).card ≤ 384 := by
  classical
  rcases (column n).eq_empty_or_nonempty with h|⟨m,hm⟩
  · simp [h]
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hs : column n ⊆ keys (direction (axis d.mvs)) := by
    intro t ht
    obtain ⟨ht,hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_filter.mpr
      ⟨he,beq_iff_eq.mpr (one_axis he hd hb ha)⟩,rfl⟩)
  refine (Finset.card_le_card hs).trans ?_
  unfold keys
  apply (List.toFinset_card_le _).trans
  rw [List.length_map,direction_count]

private theorem count_pairs {α : Type} (T : Finset (α × α)) (g : α → Finset α)
    (S : Finset α) (hS : S.card ≤ 39840) (hg : ∀ n, (g n).card ≤ 384)
    (h : ∀ m n, (m, n) ∈ T → n ∈ S ∧ m ∈ g n) : T.card ≤ 15298560 := by
  classical
  let u (n : α) := (g n) ×ˢ ({n} : Finset α)
  have hs : T ⊆ S.biUnion u := by
    rintro ⟨m,n⟩ hp
    obtain ⟨hn,hm⟩ := h m n hp
    exact Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_product.mpr ⟨hm,Finset.mem_singleton_self _⟩⟩
  have hx (n : α) : (u n).card ≤ 384 := by simpa [u] using hg n
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun n _ ↦ hx n).trans ?_))
  rw [Finset.sum_const,smul_eq_mul]
  omega

private theorem exists_rows :
    ∃ T : Finset (Pattern × Pattern),
      ∀ m n : Pattern, (m, n) ∈ T ↔ compatible (m, n) ∧ admits m n := by
  classical
  refine ⟨Finset.univ.filter (fun p ↦ compatible p ∧ admits p.1 p.2),fun m n ↦ ?_⟩
  rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

def rows := Classical.choose exists_rows

theorem row_iff (m n : Pattern) : (m, n) ∈ rows ↔ compatible (m, n) ∧ admits m n :=
  Classical.choose_spec exists_rows m n

theorem of_cell {m n : Pattern} (h : admits m n) (hc : actualCell m n ≠ 0) :
    (m, n) ∈ rows := (row_iff m n).mpr ⟨required hc,h⟩

theorem count : rows.card ≤ 15298560 := by
  classical
  have hu : (keys book).card ≤ 39840 := by
    unfold keys
    apply (List.toFinset_card_le _).trans
    rw [List.length_map,WindOct.book_size]
  apply count_pairs rows column (keys book) hu size
  intro m n hm
  obtain ⟨ha,d,hd,g,hg,rfl,rfl,_⟩ := (row_iff m n).mp hm
  exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,hg,rfl⟩),
    Finset.mem_filter.mpr ⟨WindUndo.descriptor hd,ha⟩⟩

end
end Aperanton.WilsonHaarContraction4D.WindColumn
