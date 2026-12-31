/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThePriceOfTheTouchingSkewAndStripWalksOutsideTheFourLinkExchanges4D

/-!
# Remove the skew and strip rectangle in both orders from the exact remaining domain
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SkewStripBound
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
open Aperanton.WilsonHaarContraction4D.SkewBound (live stillOpen endpoint_of_left)
open Aperanton.WilsonHaarContraction4D.WholeSixCheck (six mixedSix)
open Aperanton.WilsonHaarContraction4D.TouchingPrice (touch keep)
open Aperanton.WilsonHaarContraction4D.HingeRows (both_orders cutoffs distinct)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (leftover_iff)
open private trim from Aperanton.TheWholeOffDiagonalSquareOfTheSkewWilsonCircuitsIncludingOverlaps4D
open private in_six from Aperanton.TheDirectedSkewAndTwoFaceWilsonRowsWithTheHiddenHinge4D
open private listed from Aperanton.TheTwoSubtractionsOnTheSixStepWilsonRowsAgainstTheFullBand4D
noncomputable section
def window := live \ skewRows.offDiag
def block := (skewRows ×ˢ signedStrip) ∪ (signedStrip ×ˢ skewRows)
def remaining := weight (window \ block) (sixUp square)

set_option maxHeartbeats 3000000 in
-- Compare the concrete filtered domains in both coordinate orders.
private lemma keep_of {k s : Pattern} (hk : k ∈ skewRows) (hs : s ∈ signedStrip)
    (h : (k, s) ∈ window ∨ (s, k) ∈ window) : keep k s := by
  have hn : k ∉ signedStrip := Finset.disjoint_left.mp distinct hk
  have hs' := hs
  rw [signedStrip_eq] at hs'
  have hu := in_six (f := 2) hs'
  have hv := in_six (f := 3) hk
  have get {m n : Pattern} (hm : m ∈ six) (hna : n ∈ six)
      (hns : ¬ (m ∈ signedStrip ∧ n ∈ signedStrip)) (hw : (m, n) ∈ window) :
      (m, n) ∈ mixedSix ∧ (m, n) ∉ directed ∧ labelDistance m n ≠ 4 := by
    rw [window,live,Finset.mem_sdiff,Finset.mem_sdiff] at hw
    have h' := hw.1
    have hx : (m, n) ∈ mixedSix := by
      rw [mixedSix,Finset.mem_filter]
      exact ⟨h'.1,.inl hm⟩
    have hh := (leftover_iff m n).mp ((cutoffs hm hna hns).mp hx)
    exact ⟨hx,h'.2,fun he ↦ hh.1.2 ⟨⟨listed hm,listed hna⟩,he⟩⟩
  have hmem (hd : Disjoint (support k) (support s)) : (k, s) ∈ forwardSet := by
    rw [forwardSet,Finset.mem_filter,Finset.mem_product]
    exact ⟨⟨hk,hs⟩,hd⟩
  rcases h with h|h
  · obtain ⟨_,hd,he⟩ := get hv hu (fun a ↦ hn a.1) h
    exact ⟨fun h₀ ↦ hd (Finset.mem_union_left reverseSet (hmem h₀)),he⟩
  obtain ⟨hm,hd,he⟩ := get hu hv (fun a ↦ hn a.2) h
  have heq : labelDistance k s = labelDistance s k :=
    Finset.sum_congr rfl (fun _ _ ↦ Nat.dist_comm _ _)
  refine ⟨fun h₀ ↦ hd (Finset.mem_union_right forwardSet ?_),fun h4 ↦ he (heq.symm.trans h4)⟩
  rw [reverseSet,Finset.mem_image]
  refine ⟨(k, s),?_,rfl⟩
  rw [Finset.mem_filter]
  exact ⟨hmem h₀,(both_orders hk hs h₀).2.mp hm⟩

open scoped Classical in
private theorem cover_by {α : Type} [DecidableEq α] (S T : Finset α) (U : Finset (α × α))
    (P : α → α → Prop)
    (h : ∀ k ∈ S, ∀ s ∈ T, (k, s) ∈ U ∨ (s, k) ∈ U → P k s) :
    U ∩ ((S ×ˢ T) ∪ (T ×ˢ S)) ⊆ ((S ×ˢ T).filter fun p ↦ P p.1 p.2) ∪
      ((S ×ˢ T).filter fun p ↦ P p.1 p.2).image Prod.swap := by
  rintro ⟨m, n⟩ h₀
  rw [Finset.mem_inter,Finset.mem_union,Finset.mem_product,Finset.mem_product] at h₀
  obtain ⟨hw,hmn⟩ := h₀
  rcases hmn with ⟨hm,hn⟩ | ⟨hm,hn⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hn⟩,
      h m hm n hn (.inl hw)⟩)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(n, m),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hn,hm⟩,h n hn m hm (.inr hw)⟩,rfl⟩)

open scoped Classical in
theorem covered : window ∩ block ⊆ touch ∪ touch.image Prod.swap :=
  cover_by skewRows signedStrip window keep (fun _ hk _ hs ↦ keep_of hk hs)

private theorem two_sides (U V : Finset Pattern) (hd : Disjoint U V)
    (F : Finset (Pattern × Pattern)) (hf : F ⊆ U ×ˢ V) :
    Disjoint F (F.image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro p h h'
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h'
  exact Finset.disjoint_left.mp hd (Finset.mem_product.mp (hf h)).1
    (Finset.mem_product.mp (hf hq)).2

private theorem twice (U V : Finset Pattern) (hd : Disjoint U V)
    (F : Finset (Pattern × Pattern)) (hf : F ⊆ U ×ˢ V) :
    chargeOn (F ∪ F.image Prod.swap) = chargeOn F + chargeOn F := by
  have hr : chargeOn (F.image Prod.swap) = chargeOn F := by
    rw [chargeOn,Finset.sum_image (Prod.swap_injective.injOn)]
    exact Finset.sum_congr rfl fun p _ ↦ actualCell_comm p.2 p.1
  have he : chargeOn (F ∪ F.image Prod.swap) =
      chargeOn F + chargeOn (F.image Prod.swap) :=
    Finset.sum_union (two_sides U V hd F hf)
  rw [he,hr]

theorem both : chargeOn (window ∩ block) < 0.000115273631 := by
  classical
  have hs : touch ⊆ skewRows ×ˢ signedStrip := by
    unfold touch
    exact Finset.filter_subset _ _
  refine (charge_mono covered).trans_lt ?_
  rw [twice _ _ distinct touch hs]
  linarith only [TouchingPrice.forward]

theorem exact_price : stillOpen = 0.77745 * chargeOn (window ∩ block) + remaining := by
  have he : chargeOn (window \ block) + chargeOn (window ∩ block) = chargeOn window := by
    have hs : window ∩ block ⊆ window := Finset.inter_subset_left
    have hi := Finset.sum_sdiff hs (f := fun p ↦ actualCell p.1 p.2)
    rw [trim] at hi
    exact hi
  change weight window (sixUp square) = _
  unfold remaining weight
  linarith only [he]

theorem endpoint_of_balance (h : remaining ≤ 0.00017264017) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_left
  rw [exact_price]
  linarith only [both,h]

end
end Aperanton.WilsonHaarContraction4D.SkewStripBound
