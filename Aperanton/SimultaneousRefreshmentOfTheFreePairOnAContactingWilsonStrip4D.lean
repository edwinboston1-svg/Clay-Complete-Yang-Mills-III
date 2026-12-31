/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheDistanceOfASixLinkWilsonSkewRowFromATouchingStrip4D

/-!
# Two private strip links against a private prefix of a free skew triple
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.ContactPrefix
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
open Aperanton.WilsonHaarContraction4D.TouchingSix (reads)
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.ClosedWalksOnTheTorus4D
open private alignment shape back from
  Aperanton.TwoIndependentPrefixesForEveryRelativeDisplacementOnTheFourSiteSkewWilsonRows4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11


private lemma six_length {d : Desc} {m : ℕ} (hd : d ∈ sixAt m) : d.mvs.length = 6 := by
  have h := List.all_eq_true.mp descsH_shape d (List.mem_filter.mp hd).1
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1

set_option maxHeartbeats 1400000 in
-- Check the common-law predictor cost in each prefix length.
theorem pair {d g : Desc} (hd : d ∈ sixAt 3) (hg : g ∈ sixAt 2)
    {a b c : E} (h : Chain d a b c)
    {T : Finset E} (hc : T.card = 2) (hsep : MutuallyFree T)
    (hread : ∀ e ∈ T, e ∈ (walkD g).map Prod.fst)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 3)
    (hf : ∀ l ∈ (used n a b c).toList, l ∉ support (J g))
    (hf' : ∀ l ∈ T.toList, l ∉ support (J d))
    (ht : Apart (used n a b c).toList T.toList) :
    actualCell (J d) (J g) ≤ 0.23527^12 * (cap n * 0.28012) := by
  have hi := (six_valid 3 d hd).1
  have hj := (six_valid 2 g hg).1
  have hd' := nodup_sites_walkD hi (List.all_eq_true.mp descsH_sites d (List.mem_filter.mp hd).1)
  have hg' := nodup_sites_walkD hj (List.all_eq_true.mp descsH_sites g (List.mem_filter.mp hg).1)
  have hv : sliceVariance (pred T.toList (readWalk g)) ≤ 0.28012 := by
    have hh := OuterThree.walk_price (walkD g) (nodup_links_walkD hj) T
      (by omega) (by omega) hsep hread
    rw [hc] at hh
    exact hh
  have hu : |cov (readWalk d) (readWalk g)| ≤ Real.sqrt (cap n * 0.28012) := by
    rw [simultaneous (read_ct d) (read_ct g) ht (fixes hf) (fixes hf')]
    exact cs (ct (read_ct d) _) (ct (read_ct g) _) (SkewPairs.pricing hi h hn hn') hv
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hn₀ : 0 ≤ cap n * 0.28012 := by unfold cap; split_ifs <;> norm_num
  rw [sq_abs,Real.sq_sqrt hn₀] at hs
  rw [walk_cell hi hj hd' hg',six_length hd,six_length hg]
  have hw := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 6
  have hl := mul_self_le_mul_self (pow_nonneg ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) _) hw
  rw [← pow_add (0.23527:ℝ)] at hl
  exact mul_le_mul hl hs (sq_nonneg _) (by positivity)

def check2 (x y : List E) (n : ℕ) (a b : List E) : Bool :=
  nodupB (b.map lcode) && nonAdjB (b.map lcode) &&
  b.all (fun e ↦ !(bits x).testBit (lcode e)) &&
  (a.take n).all fun e ↦ !(bits y).testBit (lcode e) && clear e (bits b)

def possible (ms : List ℕ) (r : Tag) (n : ℕ) :=
  let y := reads r
  (shapes ms 0).any fun a ↦ y.any fun e ↦ y.any fun j ↦
    check2 (loop ms) y n a [e,j]

set_option maxHeartbeats 2000000 in
-- Transport the private pair and each member of the protected prefix.
theorem charge_at {d g : Desc} (hd : d ∈ sixAt 3) (hg : g ∈ sixAt 2)
    {n : ℕ} (hl : 1 ≤ n) (hh : n ≤ 3) (ht : possible d.mvs (rel d g) n = true) :
    actualCell (J d) (J g) ≤ 0.23527 ^ 12 * (cap n * 0.28012) := by
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp ht
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp h
  obtain ⟨y,hy,hc⟩ := List.any_eq_true.mp h
  let b := [x,y]
  change check2 _ _ _ a b = true at hc
  simp only [check2,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hn,hf⟩,hb⟩,hc⟩ := hc
  have good (e) (he : e ∈ a.take n) := List.all_eq_true.mp hc e he
  simp only [Bool.and_eq_true] at good
  obtain ⟨i,j,k,hi,hij⟩ := shape (d := d) hd a (by simpa using ha)
  have hl₁ := fun {e : E} (h : e ∈ used n i j k) ↦ back d hij n h
  let T := b.toFinset.image (trL (origin d))
  have mem {e : E} (h : e ∈ T) : trL (-origin d) e ∈ b := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    simpa [trL] using hz
  have far : MutuallyFree b.toFinset :=
    mutuallyFree_of_codes (fun z hz ↦ List.mem_map.mpr ⟨z,List.mem_toFinset.mp hz,rfl⟩) hf
  have sep : MutuallyFree T := by
    intro p i j hi hj
    apply far (trP (-origin d) p) i j
    · rw [plaqLinks3D_trP]
      exact List.mem_toFinset.mpr (mem hi)
    rw [plaqLinks3D_trP]
    exact List.mem_toFinset.mpr (mem hj)
  have card : T.card = 2 := by
    rw [Finset.card_image_of_injective _ (trL_injective _),
      List.toFinset_card_of_nodup ((nodup_of_nodupB hn).of_map _)]
    rfl
  have seen : ∀ e ∈ T, e ∈ (walkD g).map Prod.fst := by
    intro e he
    rw [← List.mem_toFinset,← support_J,← alignment d]
    have sub : b ⊆ reads (rel d g) := by
      intro z hz
      simp only [b,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact hx
      exact hy
    exact sub (mem he)
  apply pair hd hg hi card sep seen hl hh
  · intro e he he'
    have hmem : trL (-origin d) e ∈ reads (rel d g) := (alignment d g e).mpr he'
    have ht := (good _ (hl₁ (Finset.mem_toList.mp he))).1
    simp [(bit _ _).mpr hmem] at ht
  · intro e he he'
    have ht := List.all_eq_true.mp hb _ (mem (Finset.mem_toList.mp he))
    simp [(bit _ _).mpr ((in_loop d e).mpr he')] at ht
  · exact separated (origin d) b _ _ (fun _ h ↦ mem (Finset.mem_toList.mp h))
      (fun _ h ↦ (good _ (hl₁ h)).2)

end
end Aperanton.WilsonHaarContraction4D.ContactPrefix
