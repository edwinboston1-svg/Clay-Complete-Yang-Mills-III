/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThePredictionOnAnyPrivatePartOfFourFreeWilsonLinks4D

/-!
# Two independent choices of the number of refreshed longitudinal edges

The product charge is for one ordered pair, with the actual assignment
weight in both slots. No independence of the exterior traces is used.
-/

set_option autoImplicit false
set_option maxRecDepth 2600
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindJoint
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
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



structure Choices (d g : Desc) (A B : Finset E) : Prop where
  left : A ⊆ freeD d
  right : B ⊆ freeD g
  skip : ∀ e ∈ A, e ∉ support (J g)
  skip' : ∀ e ∈ B, e ∉ support (J d)
  apart : Apart A.toList B.toList

theorem free_card {d : Desc} (hd : d ∈ sixAt 4) : (freeD d).card = 4 :=
  (card_freeD (six_valid 4 d hd).1).trans (six_valid 4 d hd).2.2.2

theorem all_four {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4)
    {A B : Finset E} (h : Choices d g A B) (ha : A.card = 4) (hb : B.card = 4) :
    SeparatedPanel.separated d g := by
  have he := Finset.eq_of_subset_of_card_le h.left ((free_card hd).trans ha.symm).le
  have hf := Finset.eq_of_subset_of_card_le h.right ((free_card hg).trans hb.symm).le
  subst A B
  refine ⟨h.apart,?_,?_⟩
  · intro e he hm
    exact h.skip e he ((support_J g).symm ▸ List.mem_toFinset.mpr hm)
  · intro e he hm
    exact h.skip' e he ((support_J d).symm ▸ List.mem_toFinset.mpr hm)

theorem predict {d : Desc} (hd : d ∈ sixAt 4) {A : Finset E} (ha : A ⊆ freeD d)
    (hn : 1 ≤ A.card) :
    sliceVariance (pred A.toList (readWalk d)) ≤ (coeff A.card : ℝ) / 1000000 := by
  have hi := (six_valid 4 d hd).1
  exact WindEnergy.walk (free_card hd) (mutuallyFree_freeD hi) ha hn
    (walkD d) (nodup_links_walkD hi) (fun _ he ↦ freeD_subset he)

private lemma six_length {d : Desc} (hd : d ∈ sixAt 4) : d.mvs.length = 6 := by
  have h := List.all_eq_true.mp descsH_shape d (List.mem_filter.mp hd).1
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1


local notation "R" => ((0.23527:ℝ) ^ 12 / 1000000000000)

set_option maxHeartbeats 245000 in
-- Retain the product of the two different conditional energy prices.
theorem pair {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4)
    {A B : Finset E} (h : Choices d g A B) (ha : 1 ≤ A.card) (hb : 1 ≤ B.card) :
    actualCell (J d) (J g) ≤ R * ↑(coeff A.card * coeff B.card) := by
  have hi := (six_valid 4 d hd).1
  have hj := (six_valid 4 g hg).1
  have hd' := nodup_sites_walkD hi (List.all_eq_true.mp descsH_sites d (List.mem_filter.mp hd).1)
  have hg' := nodup_sites_walkD hj (List.all_eq_true.mp descsH_sites g (List.mem_filter.mp hg).1)
  have hu : |cov (readWalk d) (readWalk g)| ≤ Real.sqrt
      ((↑(coeff A.card) / 1000000) * (↑(coeff B.card) / 1000000)) := by
    rw [simultaneous (read_ct d) (read_ct g) h.apart
      (fixes (fun e he ↦ h.skip e (Finset.mem_toList.mp he)))
      (fixes (fun e he ↦ h.skip' e (Finset.mem_toList.mp he)))]
    exact cs (ct (read_ct d) _) (ct (read_ct g) _) (predict hd h.left ha) (predict hg h.right hb)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,Real.sq_sqrt (by positivity)] at hs
  rw [walk_cell hi hj hd' hg',six_length hd,six_length hg]
  have hw := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 6
  have hl := mul_self_le_mul_self (pow_nonneg ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) _) hw
  rw [← pow_add (0.23527:ℝ)] at hl
  refine (mul_le_mul hl hs (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul]
  ring

end
end Aperanton.WilsonHaarContraction4D.WindJoint
