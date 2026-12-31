/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSignedTripleWhenTheOtherWilsonWalkReadsTheFourthLink4D
import Aperanton.TheEightFoldedNeighboursOfAPlaquetteInTheSignedWilsonSquare4D
import Aperanton.TheReversedStripAndSmallWeightsInTheOrderedWilsonRemainder4D

/-!
# One sided returns, distinct shorter faces, and a shared shorter face

The membership tests here refer to the literal ordered tail. Membership in
a translated roster only bounds the number of patterns. A separate physical
witness is required for the price. Entries without a witness stay in the sum.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Aperanton.WilsonHaarContraction4D.Uneven
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.TwoReturns
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (signedStrip signedStrip_eq)
open Aperanton.WilsonHaarContraction4D.AllSlabs (otherEntries surplus)
open Aperanton.WilsonHaarContraction4D.JointTransfer (loss)
open Aperanton.SixtyOneSquaresNotFar4D (trP trL)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.BondMoveDecimation4D (Plane3)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (card_plaquettes_side_four)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private bonds around triples left allEdges shadow clear choices ok recover from
  Aperanton.TheOrderedMultiplicityOfTwoOverlappingWilsonStripsAtOneSharedLink4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
local notation "V₀" => Site3D Λ
local notation "Mark" => P × E × P

private def oneSide (s t : Mark) : Bool :=
  clear (left s) (allEdges t) && (choices t).any fun f ↦
    clear (f :: left t) (allEdges s) && clear (left s) (shadow (f :: left t))

private def separate (s t : Mark) : Bool :=
  clear (left s) (allEdges t) && clear (left t) (allEdges s) &&
    clear (left s) (shadow (left t))

private def book (l : List Mark) (test : Mark → Mark → Bool) :=
  l.flatMap fun a ↦ (l.filter (test a)).map fun b ↦ (a,b)

private def oneBook (i : Fin 3) :=
  book (triples (0,i)) fun s t ↦ oneSide s t && !(ok s t)

private def twoBook (i : Fin 3) :=
  book (triples (0,i)) fun s t ↦
    separate s t && s.2.2 != t.2.2 && !(oneSide s t) && !(oneSide t s)

private def sameBook (j : Plane3) :=
  let p : P := (0,j)
  let l := (bonds p).flatMap fun h ↦ (around h).map fun q ↦ (q,h,p)
  book l separate

set_option maxHeartbeats 25000000 in
-- Include all periodic directions. A fourth link is existential inside the mask.
private theorem first_count : ∀ i, (oneBook i).length = 112 := by decide +kernel

set_option maxHeartbeats 25000000 in
-- The two possible assignments of the fourth return have been removed.
private theorem second_count : ∀ i, (twoBook i).length = 136 := by decide +kernel

set_option maxHeartbeats 3000000 in
-- Use the shared face as the anchor when two or three links are common.
private theorem third_count : ∀ j, (sameBook j).length = 48 := by decide +kernel

private def copies {α : Type} [Fintype α] (src : α → V₀)
    (l : α → List (Mark × Mark)) : Finset (Pattern × Pattern) :=
  Finset.univ.biUnion fun i ↦ ((l i).map fun s ↦
    (recover (-(src i)) s.1,recover (-(src i)) s.2)).toFinset

private lemma copies_bound {α : Type} [Fintype α] (src : α → V₀)
    (l : α → List (Mark × Mark)) {n : ℕ} (hn : ∀ i, (l i).length = n) :
    (copies src l).card ≤ Fintype.card α * n := by
  unfold copies
  refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _i : α, n) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    apply (List.toFinset_card_le _).trans
    rw [List.length_map,hn]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

def singles := copies (fun e : E ↦ e.1) fun e ↦ oneBook e.2
def distinctFaces := copies (fun e : E ↦ e.1) fun e ↦ twoBook e.2
def sameFace := copies (fun p : P ↦ p.1) fun p ↦ sameBook p.2

private lemma link_card : Fintype.card (Link3D Λ) = 192 := by
  rw [Fintype.card_prod,Fintype.card_pi]
  simp [ZMod.card]

theorem sizes :
    singles.card ≤ 21504 ∧ distinctFaces.card ≤ 26112 ∧ sameFace.card ≤ 9216 := by
  refine ⟨(copies_bound (fun e : E ↦ e.1) (fun e ↦ oneBook e.2)
    (fun e ↦ first_count e.2)).trans ?_,
    (copies_bound (fun e : E ↦ e.1) (fun e ↦ twoBook e.2)
    (fun e ↦ second_count e.2)).trans ?_,
    (copies_bound (fun p : P ↦ p.1) (fun p ↦ sameBook p.2)
    (fun p ↦ third_count p.2)).trans ?_⟩
  · norm_num [link_card]
  · norm_num [link_card]
  · rw [card_plaquettes_side_four]

def mixedTest (m n : Pattern) : Prop :=
  ∃ a b : Pack, index a = m ∧ index b = n ∧ free a b ∧ avoids b a ∧
    Apart (three a) (TwoReturns.links b)

def shortTest (same : Bool) (m n : Pattern) : Prop :=
  ∃ a b : Pack, index a = m ∧ index b = n ∧ free a b ∧ free b a ∧ Apart (three a) (three b) ∧
    (if same then a.q = b.q else a.q ≠ b.q)

def takeRows (S : Finset (Pattern × Pattern)) (test : Pattern → Pattern → Prop) :
    Finset (Pattern × Pattern) := by
  classical
  exact S.filter fun p ↦ (p.1 ∈ signedStrip ∧ p.2 ∈ signedStrip) ∧ test p.1 p.2

def forward := takeRows singles mixedTest
def both := forward ∪ forward.image Prod.swap
def differentRows := takeRows distinctFaces (shortTest false)
def sameRows := takeRows sameFace (shortTest true)
def listed := both ∪ differentRows ∪ sameRows

def priced := tailEntries ∩ listed
def rest := tailEntries \ listed

def charge (S : Finset (Pattern × Pattern)) : ℝ := ∑ p ∈ S, actualCell p.1 p.2

theorem ledger : tailAmount = charge priced + charge rest := by
  unfold charge tailAmount priced rest
  rw [Finset.sum_inter_add_sum_sdiff]

theorem scope :
    priced ⊆ tailEntries ∧ (∀ m n, (m,n) ∈ priced → m ∈ signedStrip ∧ n ∈ signedStrip) := by
  classical
  have ht (S f) {p} (h : p ∈ takeRows S f) :
      p.1 ∈ signedStrip ∧ p.2 ∈ signedStrip := (Finset.mem_filter.mp h).2.1
  refine ⟨Finset.inter_subset_left,fun m n hp ↦ ?_⟩
  rcases Finset.mem_union.mp (Finset.mem_inter.mp hp).2 with hu | hh
  · rcases Finset.mem_union.mp hu with hb | hd
    · rcases Finset.mem_union.mp hb with hf | hr
      · exact ht singles mixedTest hf
      obtain ⟨⟨k,l⟩,hk,he⟩ := Finset.mem_image.mp hr
      have hl : l = m ∧ k = n := Prod.mk.inj he
      rw [← hl.1,← hl.2]
      exact (ht singles mixedTest hk).symm
    exact ht distinctFaces (shortTest false) hd
  exact ht sameFace (shortTest true) hh

private lemma class_charge (S : Finset (Pattern × Pattern)) {n : ℕ} (hn : S.card ≤ n)
    (c : ℝ) (h : ∀ m k, (m, k) ∈ S → actualCell m k ≤ 0.23527 ^ 12 * c ^ 2) :
    charge S ≤ n * (0.23527 ^ 12 * c ^ 2) := by
  refine (Finset.sum_le_sum fun p hp ↦ h p.1 p.2 hp).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

private lemma mixed_charge :
    charge both ≤ 43008 * (0.23527^12 * 0.14484^2) := by
  classical
  have hf : forward.card ≤ 21504 := (Finset.card_filter_le _ _).trans sizes.1
  have hh : both.card ≤ 43008 :=
    Finset.card_union_le _ _ |>.trans
      ((Nat.add_le_add hf (Finset.card_image_le.trans hf)).trans (by norm_num))
  have h (m n : Pattern) (hp : (m,n) ∈ forward) :
      actualCell m n ≤ 0.23527^12 * 0.14484^2 := by
    have hw : mixedTest m n := (Finset.mem_filter.mp hp).2.2
    obtain ⟨a,b,rfl,rfl,h₁,h₂,h₃⟩ := hw
    exact cell_limit h₁ h₂ h₃
  refine class_charge _ hh _ fun m n hp ↦ ?_
  rcases Finset.mem_union.mp hp with hp'|hp'
  · exact h m n hp'
  obtain ⟨⟨k,l⟩,hk,he⟩ := Finset.mem_image.mp hp'
  have hl : l = m ∧ k = n := Prod.mk.inj he
  rw [← hl.1,← hl.2,actualCell_comm]
  exact h k l hk

open MeasureTheory in
private lemma from_pair {a b : Pack} {c : ℝ}
    (hc : |∫ X, source (observable a) X * observable b X ∂sliceHaar3D SU2Group Λ| ≤ c) :
    actualCell (index a) (index b) ≤ 0.23527 ^ 12 * c ^ 2 := by
  rw [exact_cell]
  have hw := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 12
  have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at h
  exact mul_le_mul hw h (sq_nonneg _) (by positivity)

private lemma different_charge :
    charge differentRows ≤ 26112 * (0.23527^12 * 0.17098^2) := by
  classical
  have hf : differentRows.card ≤ 26112 := (Finset.card_filter_le _ _).trans sizes.2.1
  refine class_charge _ hf _ fun m n hp ↦ ?_
  have hw : shortTest false m n := (Finset.mem_filter.mp hp).2.2
  obtain ⟨a,b,rfl,rfl,h₁,h₂,h₃,hn⟩ := hw
  exact from_pair (different h₁ h₂ h₃ (by simpa using hn))

private lemma same_charge :
    charge sameRows ≤ 9216 * (0.23527^12 * 0.21451^2) := by
  classical
  have hf : sameRows.card ≤ 9216 := (Finset.card_filter_le _ _).trans sizes.2.2
  refine class_charge _ hf _ fun m n hp ↦ ?_
  have hw : shortTest true m n := (Finset.mem_filter.mp hp).2.2
  obtain ⟨a,b,rfl,rfl,h₁,h₂,h₃,_⟩ := hw
  exact from_pair (coincident h₁ h₂ h₃)

private lemma union_charge (S T : Finset (Pattern × Pattern)) :
    charge (S ∪ T) ≤ charge S + charge T := by
  unfold charge
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ actualCell_nonneg _ _)

theorem total_price : charge priced ≤ 0.000060100579 := by
  have hi : priced ⊆ both ∪ differentRows ∪ sameRows := Finset.inter_subset_right
  have hu : charge priced ≤ charge (both ∪ differentRows ∪ sameRows) :=
    Finset.sum_le_sum_of_subset_of_nonneg hi (fun p _ _ ↦ actualCell_nonneg _ _)
  linarith only [hu,union_charge (both ∪ differentRows) sameRows,union_charge both differentRows,
    mixed_charge,different_charge,same_charge]

theorem signed_remainder :
    0.06605317 * (0.598 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.598) ≤
      0.0767 * 1.598 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (charge rest - 0.000544226421) := by
  refine Folded.signed_return.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [ledger]
  linarith only [total_price]

theorem endpoint_of_remaining (h : charge rest ≤ 0.000544226421) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply Folded.endpoint_of_paid_tail
  rw [ledger]
  linarith only [total_price,h]

open Aperanton.WilsonHaarContraction4D.ReturnedStrip
  (pending heavy afterStrip strip_subset post_price post_strip chargeOn amount
    balance square_exact lightPairs reversePairs)

def combinedRows := TwoReturns.selected ∪ priced

theorem compatible :
    combinedRows ⊆ otherEntries ∧
      (∀ m n, (m,n) ∈ combinedRows → m ∈ signedStrip ∧ n ∈ signedStrip) := by
  constructor
  · refine Finset.union_subset TwoReturns.included (fun p hp ↦ ?_)
    exact (Finset.mem_sdiff.mp (scope.1 hp)).1
  intro m n hp
  rcases Finset.mem_union.mp hp with h | h
  · rw [signedStrip_eq]
    exact ((TwoReturns.selected_iff m n).mp h).1
  exact scope.2 m n h

private lemma peel (A B C : Finset (Pattern × Pattern)) :
    (A \ B) \ C = A \ (B ∪ ((A \ B) ∩ C)) := by
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  tauto

private theorem unused : rest = otherEntries \ combinedRows :=
  peel otherEntries TwoReturns.selected listed

def shortBalance := chargeOn ((pending \ (heavy ×ˢ heavy)) \ combinedRows)

-- The entire high by high term stays in the account, including its diagonal.
theorem balance_exact :
    chargeOn (afterStrip combinedRows) = shortBalance + pairAmount heavy heavy := by
  have hi := strip_subset compatible.1 compatible.2
  have hp : combinedRows ⊆ pending := fun _ h ↦ (Finset.mem_sdiff.mp (hi h)).1
  have h₁ : shortBalance + chargeOn combinedRows = balance := Finset.sum_sdiff hi
  have h₂ : chargeOn (afterStrip combinedRows) + chargeOn combinedRows = amount :=
    Finset.sum_sdiff hp
  linarith only [h₁,h₂,square_exact]

theorem whole_ledger :
    tailAmount = charge priced + (shortBalance + pairAmount heavy heavy +
      (chargeOn lightPairs + chargeOn reversePairs)) := by
  rw [ledger,unused,← balance_exact]
  exact congrArg (charge priced + ·) (post_strip compatible.1 compatible.2).1

theorem endpoint_of_short_and_heavy
    (h : shortBalance + pairAmount heavy heavy +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) ≤ 0.000543816421) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_remaining
  rw [unused]
  have hp := post_price compatible.1 compatible.2
  rw [balance_exact] at hp
  exact hp.trans (by linarith only [h])

theorem endpoint_of_band
    (h : chargeOn (afterStrip combinedRows) ≤ 0.00034582) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_short_and_heavy
  rw [← balance_exact]
  have hr : Real.sqrt (pairAmount heavy heavy) ≤ 0.0185964 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,
      ((post_strip compatible.1 compatible.2).2.trans h).trans (by norm_num)⟩
  linarith only [h,hr]

end
end Aperanton.WilsonHaarContraction4D.Uneven
