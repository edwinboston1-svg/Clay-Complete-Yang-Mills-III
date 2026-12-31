/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheWholeOffDiagonalSquareOfTheSkewWilsonCircuitsIncludingOverlaps4D

/-!
# Relative distance with periodic links on the skew and strip rows
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.TouchingSix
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
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice_val_of_mem walkChoice_val_of_not_mem)
open private alignment from
  Aperanton.TwoIndependentPrefixesForEveryRelativeDisplacementOnTheFourSiteSkewWilsonRows4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private in_six from Aperanton.TheDirectedSkewAndTwoFaceWilsonRowsWithTheHiddenHinge4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11


def reads (r : Tag) := (loop r.1).map (trL r.2)

def delta (ms : List ℕ) (r : Tag) : ℕ :=
  let y := bits (reads r)
  ((loop ms).map fun e ↦ if y.testBit (lcode e) then 0 else 2).sum

def apartB (ms : List ℕ) (r : Tag) : Bool :=
  (bits (loop ms) &&& bits (reads r)) == 0

theorem apart {d g : Desc} (h : apartB d.mvs (rel d g) = true) :
    Disjoint (support (J d)) (support (J g)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  have hm : trL (-origin d) e ∈ reads (rel d g) := (alignment d g e).mpr he'
  have hc := congrArg (fun n : ℕ ↦ n.testBit (lcode (trL (-origin d) e)))
    (beq_iff_eq.mp h)
  simp [(bit _ _).mpr hm,(bit _ _).mpr ((in_loop d e).mpr he)] at hc

private lemma on_step (d : Desc) (e : E) :
    (J d e : ℕ) = if e ∈ support (J d) then 1 else 0 := by
  simp only [support_J,List.mem_toFinset]
  split
  · exact walkChoice_val_of_mem ‹_›
  exact walkChoice_val_of_not_mem ‹_›

private lemma six_degree {d : Desc} {i : ℕ} (h : d ∈ sixAt i) :
    labelDegree (J d) = 6 :=
  (WholeSixCheck.member (in_six (m := J d) (f := i)
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,h,rfl⟩)))).1

set_option maxHeartbeats 1700000 in
-- Evaluate both sums on actual periodic supports before translating.
theorem distance {d g : Desc} (hd : d ∈ sixAt 3) (hg : g ∈ sixAt 2) :
    labelDistance (J d) (J g) = delta d.mvs (rel d g) := by
  let f : E → ℕ := fun e ↦ if e ∈ support (J g) then 0 else 2
  have h (e : E) : Nat.dist (J d e : ℕ) (J g e : ℕ) + (J d e : ℕ) =
      (J g e : ℕ) + if e ∈ support (J d) then f e else 0 := by
    rw [on_step d,on_step g]
    simp only [f,Nat.dist]
    split_ifs <;> decide
  have ht := Finset.sum_congr (rfl : (Finset.univ : Finset E) = Finset.univ) (fun e _ ↦ h e)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    show Finset.univ.filter (fun e ↦ e ∈ support (J d)) = support (J d) by ext; simp] at ht
  change labelDistance (J d) (J g) + labelDegree (J d) =
    labelDegree (J g) + ∑ e ∈ support (J d), f e at ht
  rw [six_degree hd,six_degree hg,add_comm 6] at ht
  have hh := Nat.add_right_cancel ht
  rw [hh,support_J,List.sum_toFinset f (nodup_links_walkD (six_valid 3 d hd).1),
    shifted,List.map_map]
  unfold delta
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  have hm : (bits (reads (rel d g))).testBit (lcode e) = true ↔
      trL (origin d) e ∈ support (J g) := by
    rw [bit,← alignment d]
    simp [reads,rel,trL]
  simp only [Function.comp_apply,f,hm]

end
end Aperanton.WilsonHaarContraction4D.TouchingSix
