/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnEighthMomentForFourPrivateLinksOfAWilsonWalk4D

/-!
# Simultaneous normalized four-link predictions on visible private bonds
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindOct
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
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



def book := (((descsO.filter fun d ↦ d.fr.length == 3) ++
    (descsO.filter fun d ↦ d.fr.length == 4)) ++ descsK) ++
  (descsO.filter fun d ↦ d.fr.length == 5)

theorem book_size : book.length = 39840 := by
  rw [book,List.length_append,List.length_append,List.length_append,count_descsO_three,
    count_descsO_four,count_descsO_five,length_descsK]

theorem book_good {g : Desc} (h : g ∈ book) :
    goodD g = true ∧ ((walkD g).map stepSrc).Nodup ∧ g.mvs.length = 8 := by
  simp only [book,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · obtain ⟨a,b,c,_⟩ := spec_of_mem_filter h
    exact ⟨a,b,c⟩
  · obtain ⟨a,b,c,_⟩ := spec_of_mem_filter h
    exact ⟨a,b,c⟩
  · obtain ⟨a,b,c,_⟩ := spec_of_mem_descsK h
    exact ⟨a,b,c⟩
  obtain ⟨a,b,c,_⟩ := spec_of_mem_filter h
  exact ⟨a,b,c⟩

structure Four (d g : Desc) (A B : Finset E) : Prop where
  size : A.card = 4
  size' : B.card = 4
  free : MutuallyFree A
  free' : MutuallyFree B
  read : ∀ e ∈ A, e ∈ (walkD d).map Prod.fst
  read' : ∀ e ∈ B, e ∈ (walkD g).map Prod.fst
  skip : ∀ e ∈ A, e ∉ support (J g)
  skip' : ∀ e ∈ B, e ∉ support (J d)
  apart : Apart A.toList B.toList

def admits (m n : Pattern) : Prop :=
  ∃ d ∈ sixAt 4, ∃ g ∈ book, J d = m ∧ J g = n ∧ ∃ A B, Four d g A B

theorem degrees {m n : Pattern} (h : admits m n) :
    labelDegree m = 6 ∧ labelDegree n = 8 := by
  obtain ⟨d,hd,g,hg,rfl,rfl,_⟩ := h
  exact ⟨(walk_degree (six_valid 4 d hd).1).trans (six_valid 4 d hd).2.2.1,
    (walk_degree (book_good hg).1).trans (book_good hg).2.2⟩

def rate : ℝ := 0.23527 ^ 14 * 0.030128 ^ 2

set_option maxHeartbeats 490000 in
-- One choice for each walk suffices. Additional choices carry no multiplicity.
theorem cost {m n : Pattern} (h' : admits m n) : actualCell m n ≤ rate := by
  obtain ⟨d,hd,g,hg,rfl,rfl,A,B,h⟩ := h'
  obtain ⟨hi,hd',hl,_⟩ := six_valid 4 d hd
  obtain ⟨hj,hg',hl'⟩ := book_good hg
  have hu : |cov (readWalk d) (readWalk g)| ≤ Real.sqrt (0.030128*0.030128) := by
    rw [simultaneous (read_ct d) (read_ct g) h.apart
      (fixes (fun e he ↦ h.skip e (Finset.mem_toList.mp he)))
      (fixes (fun e he ↦ h.skip' e (Finset.mem_toList.mp he)))]
    exact cs (ct (read_ct d) _) (ct (read_ct g) _)
      (FourthPrivate.walk_price _ (nodup_links_walkD hi) A h.size h.free h.read)
      (FourthPrivate.walk_price _ (nodup_links_walkD hj) B h.size' h.free' h.read')
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,Real.sq_sqrt (by norm_num),← sq] at hs
  rw [walk_cell hi hj hd' hg',hl,hl',← pow_add,rate]
  have hf : 0 ≤ fundamental :=
    (by norm_num : (0:ℝ) ≤ 0.23526).trans fundamental_window.1
  exact mul_le_mul (pow_le_pow_left₀ hf fundamental_window.2 14) hs (sq_nonneg _) (by positivity)

end
end Aperanton.WilsonHaarContraction4D.WindOct
