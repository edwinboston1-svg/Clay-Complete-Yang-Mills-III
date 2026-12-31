/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoOrderedWilsonBlocksWithAtMostFiveOccupiedLinks4D

/-!
# The mixed orders of every four-bond return

The charge of a rectangle uses the Gram inequality for the double-centered
spatial kernel. The auxiliary outer square includes the old deleted rows,
so its cost is used only inside the Gram bound. Neither the deleted rows
nor the denominator and mismatch credits are entered twice.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.RepeatedRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.Rooted (contacts square)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip
  (chargeOn charge_mono charge_nonneg rectangle_charge heavy)
open Aperanton.WilsonHaarContraction4D.ThreeSheets (deep)
open Aperanton.WilsonHaarContraction4D.JointTransfer (bandPrice loss)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (restCharge)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private pair_swap from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open private left_mem from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open private band_eq from Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D
open private unused from Aperanton.TheThreeRemainingSeparatedTripleClassesOnTheSignedWilsonStrip4D
open private contact_debit from Aperanton.TheTwoOrderedWilsonRemaindersWithDifferentSpinCutoffs4D

noncomputable section
local notation "T" => middleList 194
local notation "I₂" => (Pattern × Pattern)

def weight (C B : Finset I₂) := 0.77745 * chargeOn C + chargeOn B

def small (A : Finset I₂) :=
  A.filter fun p ↦ (support p.1).card ≤ 5 ∨ (support p.2).card ≤ 5

def sixUp (A : Finset I₂) := A \ small A

theorem sixUp_iff (A : Finset I₂) (m n : Pattern) :
    (m, n) ∈ sixUp A ↔ (m, n) ∈ A ∧ 6 ≤ (support m).card ∧ 6 ≤ (support n).card := by
  simp only [sixUp,small,Finset.mem_sdiff,Finset.mem_filter]
  constructor
  · rintro ⟨h,g⟩
    have hx : ¬ ((support m).card ≤ 5 ∨ (support n).card ≤ 5) := fun h₁ ↦ g ⟨h,h₁⟩
    exact ⟨h,by omega,by omega⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨h,fun hh ↦ by rcases hh.2 with a|a <;> omega⟩

theorem exact_cost :
    weight contacts square =
      weight (sixUp contacts) (sixUp square) + weight (small contacts) (small square) := by
  have h (A : Finset I₂) : chargeOn (sixUp A) + chargeOn (small A) = chargeOn A :=
    Finset.sum_sdiff (Finset.filter_subset _ A)
  unfold weight
  linarith only [h contacts,h square]

set_option maxHeartbeats 2400000 in
-- Follow both slots through every set difference down to the frozen rows.
private lemma inside {m n : Pattern} (h : (m, n) ∈ contacts) :
    m ∈ T ∧ n ∈ T := by
  classical
  have hs := (Finset.mem_sdiff.mp h).1
  have hr := (Finset.mem_sdiff.mp hs).1
  have ha := (Finset.mem_sdiff.mp hr).1
  have hp := (Finset.mem_sdiff.mp ha).1
  have ho := (Finset.mem_sdiff.mp hp).1
  have hl := (Finset.mem_sdiff.mp ho).1
  have ht := (Finset.mem_sdiff.mp hl).1
  have hv := (Finset.mem_sdiff.mp ht).1
  exact ((left_mem m n).mp (Finset.mem_filter.mp hv).1).1.1.1

private lemma deeper {m n : Pattern} (h : (m, n) ∈ square) :
    (m ∈ T ∧ 10 ≤ labelDegree m) ∧ (n ∈ T ∧ 10 ≤ labelDegree n) := by
  have hx {a : Pattern} (ha : a ∈ deep) : a ∈ T ∧ 10 ≤ labelDegree a :=
    let hi := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1
    ⟨hi.1,hi.2.1⟩
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp h).1
  exact ⟨hx hu,hx hv⟩

private lemma rectangle (A : Finset I₂) (U : Finset Pattern)
    (hu : ∀ m n, (m, n) ∈ A → actualCell m n ≠ 0 →
      (m ∈ U ∧ n ∈ T) ∨ (m ∈ T ∧ n ∈ U)) :
    chargeOn A ≤ 2 * pairAmount U T := by
  classical
  let H := A.filter fun p ↦ actualCell p.1 p.2 ≠ 0
  have h : chargeOn A = chargeOn H := by
    unfold H chargeOn
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split
    · rfl
    · next he => exact not_not.mp he
  have hs : H ⊆ (U ×ˢ T) ∪ (T ×ˢ U) := by
    rintro ⟨m,n⟩ hp
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_union,Finset.mem_product,Finset.mem_product]
    exact hu m n ha hb
  have he : chargeOn ((U ×ˢ T) ∪ (T ×ˢ U)) + chargeOn ((U ×ˢ T) ∩ (T ×ˢ U)) =
      chargeOn (U ×ˢ T) + chargeOn (T ×ˢ U) :=
    Finset.sum_union_inter (f := fun p : I₂ ↦ actualCell p.1 p.2)
  rw [rectangle_charge,rectangle_charge,pair_swap T,← two_mul] at he
  rw [h]
  exact (charge_mono hs).trans ((le_add_of_nonneg_right (charge_nonneg _)).trans_eq he)

set_option maxHeartbeats 2000000 in
-- Check disjointness and trace both orientations of the small-support mask.
theorem all_small :
    chargeOn (small contacts) + chargeOn (small square) ≤ 2 * pairAmount repeatedSet T := by
  have hd : Disjoint contacts square := Finset.disjoint_left.mpr fun _ h h' ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_sdiff.mp h').1
  have he : chargeOn (small contacts ∪ small square) =
      chargeOn (small contacts) + chargeOn (small square) :=
    Finset.sum_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [← he]
  apply rectangle
  intro m n hp hc
  have hm : m ∈ T ∧ n ∈ T ∧ ((support m).card ≤ 5 ∨ (support n).card ≤ 5) := by
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
      exact ⟨(inside ha).1,(inside ha).2,hb⟩
    · obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
      exact ⟨(deeper ha).1.1,(deeper ha).2.1,hb⟩
  rcases hm.2.2 with h|h
  · exact Or.inl ⟨(covered hc h (Finset.mem_filter.mp hm.1).2.1).1,hm.2.1⟩
  · have hn : actualCell n m ≠ 0 := by rwa [actualCell_comm]
    exact Or.inr ⟨hm.1,(covered hn h (Finset.mem_filter.mp hm.2.1).2.1).1⟩

theorem deep_small :
    chargeOn (small square) ≤ 2 * pairAmount highSet T := by
  apply rectangle
  intro m n hp hc
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨hm,h₁⟩,⟨hn,h₂⟩⟩ := deeper ha
  rcases hb with h|h
  · exact Or.inl ⟨(covered hc h (by omega)).2 h₁,hn⟩
  · have hh : actualCell n m ≠ 0 := by rwa [actualCell_comm]
    exact Or.inr ⟨hm,(covered hh h (by omega)).2 h₂⟩

def radius := Real.sqrt (restCharge + 0.000440711458)

theorem gram_radius : pairAmount T T ≤ radius^2 := by
  have hn : 0 ≤ restCharge := Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  rw [radius,Real.sq_sqrt (by linarith only [hn]),← band_eq,
    JointDiagonal.split_square,JointExchange4D.split_rest]
  linarith only [JointDiagonal.diagonal_bound,PrivateBond.improved_exchange,
    SeparatedPanel.split_price]

open Aperanton.WilsonHaarContraction4D.OffWalk (kernelPart pair_kernel)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm_add_const_mul_self cenForm_self_nonneg)
open private sq_le_mul_of_forall_nonneg from
  Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open private part_ct part_symm from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private sp_ct compare_sp from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

/-- Both weighted spin sums are centered together. The common fourth
power of the spatial mass cancels before taking the square root. -/
theorem ordered_gram (S U : Finset Pattern) :
    pairAmount S U ^ 2 ≤ pairAmount S S * pairAmount U U := by
  apply sq_le_mul_of_forall_nonneg
  intro a
  let μ := sliceHaar3D SU2Group (fun _ ↦ 2 * 2)
  have h := cenForm_self_nonneg μ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
    (fun X Y ↦ kernelPart S X Y + a * kernelPart U X Y)
    ((part_ct S).add (continuous_const.mul (part_ct U)))
    (fun X Y ↦ by rw [part_symm S X Y,part_symm U X Y])
  dsimp only [μ] at h
  rw [cenForm_add_const_mul_self _ sp_ct.1 _ _ (part_ct S) (part_ct U),
    pair_kernel,pair_kernel,pair_kernel] at h
  apply nonneg_of_mul_nonneg_right _ (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
  linarith only [h]

private theorem mixed (S : Finset Pattern) {p : ℝ} (hp : 0 ≤ p)
    (h : pairAmount S S ≤ p ^ 2) : pairAmount S T ≤ p * radius := by
  have hq : 0 ≤ pairAmount T T := by rw [← rectangle_charge]; exact charge_nonneg _
  have ht : 0 ≤ radius := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hp ht)
  rw [mul_pow]
  exact (ordered_gram _ _).trans (mul_le_mul h gram_radius hq (sq_nonneg _))

theorem price_small :
    weight (small contacts) (small square) ≤ 0.00063649 * radius := by
  have h := mixed _ (by norm_num : (0:ℝ) ≤ 0.00040645)
    (repeated_square.trans (by norm_num))
  have h' := mixed _ (by norm_num : (0:ℝ) ≤ 0.00001011) high_square
  unfold weight
  linarith only [h,h',all_small,deep_small,show 0 ≤ radius from Real.sqrt_nonneg _]

private lemma retained_charge :
    Uneven.charge Uneven.rest ≤ 0.000544226421 +
      1.28627 * (weight contacts square - 0.00034440519) := by
  rw [unused]
  have hp := ReturnedStrip.post_price Uneven.compatible.1 Uneven.compatible.2
  change chargeOn (AllSlabs.otherEntries \ Uneven.combinedRows) ≤ _
  unfold weight
  linarith only [hp,contact_debit]

set_option maxHeartbeats 2000000 in
-- Use the full band only in this auxiliary quadratic estimate.
theorem radius_ineq :
    radius^2 ≤ 0.001062534088 + 0.01064683 * radius +
      1.28627 * (weight contacts square - 0.00034440519) := by
  have hn : 0 ≤ restCharge := Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  have hs : TwoReturns.tailAmount ≤ 0.000060100579 + Uneven.charge Uneven.rest := by
    rw [Uneven.ledger]
    exact add_le_add Uneven.total_price le_rfl
  have ht : AllSlabs.otherAmount ≤ TwoReturns.tailAmount + 0.000014782572 := by
    rw [TwoReturns.split]
    exact add_le_add le_rfl TwoReturns.directed_price
  unfold radius
  rw [Real.sq_sqrt (by linarith only [hn])]
  linarith only [PlanarDifference.remaining,AllSlabs.pay_diagonal,hs,ht,retained_charge]

/-- A bound on all the removed rows in the original units. The only
variable on the right is the weighted cost already in the endpoint theorem. -/
theorem absorbed :
    0.06605717 * (weight (small contacts) (small square) - 0.000024411) ≤
      0.00063649 * 1.28627 * (weight contacts square - 0.00034440519) := by
  linarith only [sq_nonneg (radius - 0.038352),radius_ineq,price_small]

theorem endpoint_of_sixUp
    (h : weight (sixUp contacts) (sixUp square) ≤ 0.00031999419) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hp : weight contacts square ≤ 0.00034440519 := by
    linarith only [exact_cost,absorbed,h]
  exact Rooted.endpoint_of_weighted hp

end
end Aperanton.WilsonHaarContraction4D.RepeatedRows
