/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllMixedOrdersOfTheRepeatedFourBondRowsAtTheWilsonEndpoint4D

/-!
# The six-step rows inside the full middle band

The private-link variance floor applies on the entire listed six-step
family. On the subfamily with four free links use the stronger floor.
One correction removes the intersection of the two rectangular upper
bounds. A second removes the diagonal forbidden by the actual mask.

The lower tests concern pricing with an envelope radius from the band
quadratic at zero excess. They give no lower bound on the actual
off-diagonal sum. Even the corrected price still needs a bound on
the correlated six-step square and on the other rows.
-/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WholeSixCheck
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel panel_member panel_size)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice nodup_sites_walkD descsH_sites)
open private read_ct sixAt from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private fluctuation_cost fluctuation_pair from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
noncomputable section
local notation "J" => descChoice 11
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

def six := keys descsH

theorem nodup_six : (descsH.map J).Nodup := by
  have ph : descsH.Pairwise fun a b ↦
      Aperanton.ClosedTrailsOnTheSlice4D.linkSet (walkD a) ≠
        Aperanton.ClosedTrailsOnTheSlice4D.linkSet (walkD b) :=
    (List.pairwise_append.mp (List.pairwise_append.mp descs_pairwise).2.1).2.1
  have hn : (descsH.map J).Nodup := by
    change (descsH.map J).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    refine ph.imp ?_
    intro d e h hde
    apply h
    have hx := congrArg support hde
    rw [support_J,support_J] at hx
    exact hx
  exact hn

theorem six_size : six.card = 2560 := by
  rw [six,keys,List.toFinset_card_of_nodup nodup_six,List.length_map,length_descsH]

theorem member {m : Pattern} (hm : m ∈ six) :
    labelDegree m = 6 ∧ 0.000000008 ≤ actualCell m m := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hg := List.all_eq_true.mp descsH_good d hd
  have hs := nodup_sites_walkD hg (List.all_eq_true.mp descsH_sites d hd)
  have ht := List.all_eq_true.mp descsH_shape d hd
  rw [Bool.and_eq_true] at ht
  have hl : d.mvs.length = 6 := beq_iff_eq.mp ht.1
  refine ⟨(walk_degree hg).trans hl,?_⟩
  rw [walk_cell hg hg hs hs,hl]
  have h : 0.529 ≤ ∫ X, source (readWalk d) X * readWalk d X ∂μ₃ := by
    rw [← fluctuation_pair (read_ct d) (read_ct d),fluctuation_cost (read_ct d)]
    have hne := walkD_ne_nil hg
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _
      (show (walkD d).map Prod.fst ≠ [] by simpa using hne)
    simpa using PrivateBond.regression hg e he
      (show Continuous (fun _ : Ω ↦ (0:ℝ)) from continuous_const)
      (fun _ _ ↦ rfl) 0
  have hp := pow_le_pow_left₀ (by norm_num) fundamental_window.1 6
  have hb := mul_self_le_mul_self (by norm_num) hp
  exact le_trans (by norm_num) (mul_le_mul hb (pow_le_pow_left₀ (by norm_num) h 2)
    (by norm_num) (mul_self_nonneg _))

theorem six_floor : 0.0000340736 ≤ ∑ m ∈ six, actualCell m m := by
  have hsub : panel ⊆ six := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,rfl⟩)
  have hcard : (six \ panel).card = 1408 := by
    rw [Finset.card_sdiff_of_subset hsub,six_size,panel_size]
  rw [← Finset.sum_sdiff hsub]
  have h₁ := Finset.sum_le_sum (s := six \ panel)
    (fun m hm ↦ (member (Finset.mem_sdiff.mp hm).1).2)
  have h₂ := Finset.sum_le_sum (s := panel) (fun m hm ↦ (panel_member hm).2.2)
  norm_num [Finset.sum_const,hcard,panel_size,nsmul_eq_mul] at h₁ h₂
  linarith only [h₁,h₂]

theorem principal : 0.0000340736 ≤ pairAmount six six := by
  refine six_floor.trans (Finset.sum_le_sum fun m hm ↦ ?_)
  exact Finset.single_le_sum (f := actualCell m) (fun n _ ↦ actualCell_nonneg _ _) hm

/-- This checks the price before subtracting either overlap.
The second inequality on the radius is a condition for a scalar
upper envelope. It is not asserted of the actual band norm. -/
theorem no_wholesale {p r : ℝ} (hp : 0 ≤ p) (hs : pairAmount six six ≤ p ^ 2)
    (hr : 0 ≤ r) (hb : 0.001062534088 + 0.01064683 * r ≤ r ^ 2) :
    0.00034806 < 2 * 0.77745 * p * r := by
  have hl : 0.005837 ≤ p := by
    apply le_of_sq_le_sq _ hp
    exact le_trans (by norm_num) (principal.trans hs)
  have hr' : 0.03835 ≤ r := by
    by_contra! hlt
    linarith only [hb,mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
      (show 0 < r + 0.02770317 by linarith)]
  have h := mul_le_mul hl hr' (by norm_num) hp
  linarith only [h]

open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn charge_mono rectangle_charge)
open Aperanton.WilsonHaarContraction4D.Rooted (contacts)
open private left_mem from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open private pair_swap from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

private lemma listed : six ⊆ listedCycles := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hl := List.all_eq_true.mp descsH_shape d hd
  have hh (i : ℕ) (he : (d.fr.length == i) = true) : J d ∈ keys (sixAt i) :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,he⟩,rfl⟩)
  simp only [Bool.and_eq_true,Bool.or_eq_true] at hl
  unfold listedCycles
  simp only [Finset.mem_union]
  rcases hl.2 with h|h|h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hh 2 h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hh 3 h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (hh 4 h))))

local notation "T" => middleList 194
local notation "I₂" => (Pattern × Pattern)
theorem band : six ⊆ T := listed.trans listed_band

set_option maxHeartbeats 2400000 in
-- Keep the no-diagonal clause through the ordered deletions.
private lemma domain {m n : Pattern} (h : (m, n) ∈ contacts) :
    (m ∈ T ∧ n ∈ T) ∧ ¬ (m ∈ listedCycles ∧ m = n) := by
  classical
  have hs := (Finset.mem_sdiff.mp h).1
  have hr := (Finset.mem_sdiff.mp hs).1
  have ha := (Finset.mem_sdiff.mp hr).1
  have hp := (Finset.mem_sdiff.mp ha).1
  have ho := (Finset.mem_sdiff.mp hp).1
  have hl := (Finset.mem_sdiff.mp ho).1
  have ht := (Finset.mem_sdiff.mp hl).1
  have hv := (Finset.mem_sdiff.mp ht).1
  exact ((left_mem m n).mp (Finset.mem_filter.mp hv).1).1.1

private lemma sum_rectangles {A : Finset I₂} {U B : Finset Pattern} (band : U ⊆ B)
    (hd : Disjoint A U.diag)
    (hx : A ∪ U.diag ⊆ (U ×ˢ B) ∪ (B ×ˢ U))
    (floor : 0.0000340736 ≤ ∑ m ∈ U, actualCell m m) :
    chargeOn A + 0.0000340736 + pairAmount U U ≤ 2 * pairAmount U B := by
  have hi : U ×ˢ U ⊆ (U ×ˢ B) ∩ (B ×ˢ U) := by
    rintro ⟨m, n⟩ hp
    rw [Finset.mem_product] at hp
    rw [Finset.mem_inter,Finset.mem_product,Finset.mem_product]
    exact ⟨⟨hp.1,band hp.2⟩,band hp.1,hp.2⟩
  have hb := add_le_add (charge_mono hx) (charge_mono hi)
  have he : chargeOn ((U ×ˢ B) ∪ (B ×ˢ U)) + chargeOn ((U ×ˢ B) ∩ (B ×ˢ U)) =
      chargeOn (U ×ˢ B) + chargeOn (B ×ˢ U) :=
    Finset.sum_union_inter (f := fun p : I₂ ↦ actualCell p.1 p.2)
  have hdg : chargeOn (A ∪ U.diag) = chargeOn A + ∑ m ∈ U, actualCell m m := by
    unfold chargeOn
    rw [Finset.sum_union hd,Finset.sum_diag]
  rw [he,hdg,rectangle_charge,rectangle_charge,rectangle_charge,pair_swap B] at hb
  linarith only [hb,floor]

set_option maxHeartbeats 1200000 in
-- Relate the finset diagonal to the two directed rectangles.
/-- This bound reuses a full band inside an upper estimate. The diagonal
lies outside the mask, and the whole six-by-six square is counted twice
in the two rectangles. Both corrections are needed. -/
theorem two_corrections {A : Finset I₂} (h : A ⊆ contacts)
    (ha : ∀ p ∈ A, p.1 ∈ six ∨ p.2 ∈ six) :
    chargeOn A + 0.0000340736 + pairAmount six six ≤ 2 * pairAmount six T := by
  have hd : Disjoint A six.diag := by
    rw [Finset.disjoint_left]
    rintro ⟨m, n⟩ hm hn
    exact (domain (h hm)).2 ⟨listed (Finset.mem_diag.mp hn).1,(Finset.mem_diag.mp hn).2⟩
  have hx : A ∪ six.diag ⊆ (six ×ˢ T) ∪ (T ×ˢ six) := by
    rintro ⟨m, n⟩ hp
    rw [Finset.mem_union,Finset.mem_product,Finset.mem_product]
    rcases Finset.mem_union.mp hp with a|a
    · have hh := (domain (h a)).1
      exact (ha _ a).imp (fun b ↦ ⟨b,hh.2⟩) (fun b ↦ ⟨hh.1,b⟩)
    obtain ⟨hm,hn⟩ := Finset.mem_diag.mp a
    change m = n at hn
    subst n
    exact Or.inl ⟨hm,band hm⟩
  exact sum_rectangles band hd hx six_floor

theorem one_correction_too_costly {p r : ℝ} (hp : 0 ≤ p)
    (hs : pairAmount six six ≤ p ^ 2) (hle : p ≤ r)
    (hb : 0.001062534088 + 0.01064683 * r ≤ r ^ 2) :
    0.00032156 < 0.77745 * (2*p*r - p ^ 2) := by
  have hl : 0.005837 ≤ p := by
    apply le_of_sq_le_sq _ hp
    exact le_trans (by norm_num) (principal.trans hs)
  have hr' : 0.03835 ≤ r := by
    by_contra! hlt
    linarith only [hb,mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
      (show 0 < r + 0.02770317 by linarith only [hp,hle])]
  linarith only [hr',mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 2*r - p - 0.005837 by linarith only [hle,hl])]


open Aperanton.WilsonHaarContraction4D.RepeatedRows
  (sixUp sixUp_iff ordered_gram gram_radius radius)

def mixedSix := (sixUp contacts).filter fun p ↦ p.1 ∈ six ∨ p.2 ∈ six

set_option maxHeartbeats 800000 in
-- Apply the mixed Gram estimate to the full band only once.
theorem signed_six :
    chargeOn mixedSix + 0.0000340736 + pairAmount six six ≤
      2 * Real.sqrt (pairAmount six six) * radius := by
  have hs : mixedSix ⊆ contacts := by
    rintro ⟨m, n⟩ h
    exact ((sixUp_iff contacts m n).mp (Finset.mem_filter.mp h).1).1
  have h := two_corrections hs (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hp : 0 ≤ pairAmount six six := le_trans (by norm_num) principal
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt hp]
  exact (ordered_gram six T).trans (mul_le_mul_of_nonneg_left gram_radius hp)

end
end Aperanton.WilsonHaarContraction4D.WholeSixCheck
