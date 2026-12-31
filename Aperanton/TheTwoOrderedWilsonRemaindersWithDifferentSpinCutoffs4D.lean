/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheCenteredWilsonEnergyAgainstANonnegativeSumOfPhysicalSpinKernels4D

/-!
# Directed tails of the short contacts and the joint square

The cutoff on a second label depends on the first. In the short rows it
therefore reaches degrees below the uniform cutoff on the full square.
The split is on the union of the ordered sets. The intersecting parts of
the upper estimates never become subtractions from the original budget.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Aperanton.WilsonHaarContraction4D.Rooted
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.ThreeSheets
  (shortRows deep shortRows_contact endpoint_of_remainder)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip
  (chargeOn charge_nonneg charge_mono rectangle_charge)
open Aperanton.WilsonHaarContraction4D.JointTransfer (repeat_cap)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private assignmentWeight_nn from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "R" => (0.23527 : ℝ)
local notation "I₂" => (Pattern × Pattern)

private theorem exists_wide :
    ∃ S : Finset I₂, ∀ m n, (m, n) ∈ S ↔ assignmentWeight n ≤ R^92 := by
  refine ⟨Finset.univ.filter (fun p ↦ assignmentWeight p.2 ≤ R^92),fun m n ↦ ?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

private theorem exists_skew :
    ∃ S : Finset I₂, ∀ m n, (m, n) ∈ S ↔ (4:ℝ)^labelDegree m * assignmentWeight n ≤ R^68 := by
  refine ⟨Finset.univ.filter (fun p ↦ (4:ℝ)^labelDegree p.1 * assignmentWeight p.2 ≤ R^68),
    fun m n ↦ ?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

def wide := Classical.choose exists_wide
def skew := Classical.choose exists_skew

theorem mem_wide (m n : Pattern) : (m, n) ∈ wide ↔ assignmentWeight n ≤ R^92 :=
  Classical.choose_spec exists_wide m n

theorem mem_skew (m n : Pattern) :
    (m, n) ∈ skew ↔ (4:ℝ)^labelDegree m * assignmentWeight n ≤ R^68 :=
  Classical.choose_spec exists_skew m n

set_option maxHeartbeats 3400000 in
-- Evaluate the full diagonal, density powers and weight cutoff together.
theorem wide_price : chargeOn wide ≤ 0.000000487423 := by
  refine (varying_rows wide (r := R^92) assignmentWeight_nn kernel_positive diagonal
    (by positivity) (by positivity) (fun _ ↦ R^92) (fun _ ↦ by positivity)
    (fun _ ↦ le_rfl) (fun m n ↦ (mem_wide m n).mp)).trans ?_
  norm_num [spatialCost]

set_option maxHeartbeats 3200000 in
-- Clear the variable row divisor and evaluate the two rational powers.
theorem skew_price : chargeOn skew ≤ 0.000000216867 := by
  refine (varying_rows skew (r := R^68) comparison_nn comparison_positive short_diagonal
    (by norm_num) (by positivity) (fun m ↦ R^68 / 4^labelDegree m)
    (fun _ ↦ by positivity) ?_ ?_).trans ?_
  · intro m
    refine (mul_le_mul_of_nonneg_left (compare_weights m) (by positivity :
      0 ≤ R^68 / 4^labelDegree m)).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  · intro m n h
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mem_skew m n).mp h
  · norm_num [spatialCost]

private lemma add_price (S T : Finset I₂) : chargeOn (S ∪ T) ≤ chargeOn S + chargeOn T := by
  have h : chargeOn (S ∪ T) + chargeOn (S ∩ T) = chargeOn S + chargeOn T :=
    Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun p ↦ actualCell p.1 p.2)
  exact (le_add_of_nonneg_right (charge_nonneg _)).trans_eq h

def forward := wide ∪ skew

def both := forward ∪ forward.image Prod.swap

theorem both_price : chargeOn both ≤ 0.00000140858 := by
  have h : chargeOn (forward.image Prod.swap) = chargeOn forward := by
    unfold chargeOn
    rw [Finset.sum_image Prod.swap_injective.injOn]
    exact Finset.sum_congr rfl fun p _ ↦ actualCell_comm _ _
  refine (add_price _ _).trans ?_
  rw [h]
  have h' : chargeOn forward ≤ 0.000000487423 + 0.000000216867 :=
    (add_price wide skew).trans (add_le_add wide_price skew_price)
  exact (add_le_add h' h').trans (by norm_num)

def domain := shortRows ∪ (deep ×ˢ deep)

def leftOver := domain \ both

theorem partition :
    chargeOn shortRows + pairAmount deep deep =
      chargeOn (domain ∩ both) + chargeOn leftOver := by
  have hd : Disjoint shortRows (deep ×ˢ deep) :=
    Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2
  have hu : chargeOn domain = chargeOn shortRows + chargeOn (deep ×ˢ deep) :=
    Finset.sum_union hd
  rw [rectangle_charge] at hu
  rw [← hu]
  exact (Finset.sum_inter_add_sum_sdiff _ _ _).symm

theorem removed_price : chargeOn (domain ∩ both) ≤ 0.00000140858 :=
  (charge_mono Finset.inter_subset_right).trans both_price

private theorem forward_limit (m n : Pattern) (h : (m, n) ∉ forward) :
    labelDegree n < 92 ∧ labelDegree n < 68 + labelDegree m := by
  constructor
  · by_contra! hv
    apply h
    refine Finset.mem_union_left _ ((mem_wide m n).mpr ?_)
    simpa only [show (92:ℕ) - 192 = 0 by decide,pow_zero,mul_one] using repeat_cap 92 n hv
  · by_contra! hv
    apply h
    refine Finset.mem_union_right _ ((mem_skew m n).mpr ?_)
    have hl : assignmentWeight n ≤ R^(68+labelDegree m) :=
      (repeat_cap _ n hv).trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)))
    change (4:ℝ)^labelDegree m * assignmentWeight n ≤ _
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    rw [pow_add,mul_left_comm,← mul_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

set_option maxHeartbeats 1500000 in
-- Pass both ordered pairs through the transposed mask.
theorem limits {m n : Pattern} (h : (m, n) ∈ leftOver) :
    (labelDegree n < 92 ∧ labelDegree n < 68 + labelDegree m) ∧
    (labelDegree m < 92 ∧ labelDegree m < 68 + labelDegree n) := by
  have hn := (Finset.mem_sdiff.mp h).2
  exact ⟨forward_limit m n (fun he ↦ hn (Finset.mem_union_left _ he)),
    forward_limit n m (fun he ↦ hn (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(n,m),he,rfl⟩)))⟩

theorem contact_limit {m n : Pattern} (h : (m, n) ∈ leftOver) (hs : (m, n) ∈ shortRows) :
    (labelDegree m = 6 ∧ labelDegree n < 74) ∨
    (labelDegree m = 8 ∧ labelDegree n < 76) ∨
    (labelDegree n = 6 ∧ labelDegree m < 74) ∨
    (labelDegree n = 8 ∧ labelDegree m < 76) := by
  have ht := shortRows_contact hs
  have hl := limits h
  omega

theorem endpoint_of_leftOver
    (h : chargeOn leftOver ≤ 0.00034440095) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_remainder
  rw [partition]
  exact (add_le_add removed_price h).trans (by norm_num)

open Aperanton.WilsonHaarContraction4D.ReturnedStrip (afterStrip heavy)
open Aperanton.WilsonHaarContraction4D.Uneven (combinedRows shortBalance)
open Aperanton.WilsonHaarContraction4D.JointTransfer (loss)
open Aperanton.WilsonHaarContraction4D.AllSlabs (surplus)
open private unused from
  Aperanton.TheThreeRemainingSeparatedTripleClassesOnTheSignedWilsonStrip4D

def contacts := shortRows \ both
def square := (deep ×ˢ deep) \ both

set_option maxHeartbeats 1600000 in
-- Check the disjoint union after intersecting the two order filters.
theorem separated : chargeOn leftOver = chargeOn contacts + chargeOn square := by
  have he : leftOver = contacts ∪ square :=
    Finset.union_sdiff_distrib shortRows (deep ×ˢ deep) both
  have hd : Disjoint contacts square := Finset.disjoint_left.mpr fun _ h he ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_sdiff.mp he).1
  rw [he]
  exact Finset.sum_union hd

private theorem contact_subset : chargeOn contacts ≤ shortBalance := by
  apply ReturnedStrip.charge_mono
  rintro ⟨m,n⟩ hp
  obtain ⟨hl,hb⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1
  obtain ⟨ha,hd⟩ := Finset.mem_sdiff.mp hl
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp ha
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,fun he ↦ hb ?_⟩,hn⟩
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
  exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,fun h ↦ hd (Finset.mem_union_right _
    (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩))⟩,Finset.mem_sdiff.mpr ⟨hy,fun h ↦
      hd (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩))⟩⟩

private lemma reverse_tangent :
    0.01064683 * Real.sqrt (pairAmount heavy heavy) ≤
    0.28627 * pairAmount heavy heavy + 0.01064683^2 / (4 * 0.28627) := by
  have hp : 0 ≤ pairAmount heavy heavy := by
    rw [← rectangle_charge]
    exact charge_nonneg _
  linarith only [Real.sq_sqrt hp,
    sq_nonneg (2 * 0.28627 * Real.sqrt (pairAmount heavy heavy) - 0.01064683)]

set_option maxHeartbeats 2500000 in
-- The reverse rectangle is priced by the heavy square alone.
private theorem contact_debit :
    chargeOn (afterStrip combinedRows) + 0.01064683 * Real.sqrt (pairAmount heavy heavy) -
        0.000543816421 ≤
      1.28627 * (0.77745 * chargeOn contacts + chargeOn square - 0.00034440519) := by
  have h : chargeOn (afterStrip combinedRows) ≤
      0.00000001047 + (0.00000140858 + (chargeOn contacts + chargeOn square)) := by
    rw [ThreeSheets.full_charge,partition,separated]
    exact add_le_add ((charge_mono Finset.inter_subset_right).trans ThreeSheets.ordered)
      (add_le_add removed_price le_rfl)
  linarith only [h,Uneven.balance_exact,contact_subset,charge_nonneg contacts,reverse_tangent]

set_option maxHeartbeats 2400000 in
-- The full-period surplus, mismatch and centered loss occur once on the left.
theorem signed :
    0.06605317 * (0.598 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.598) ≤
      0.0767 * 1.598 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (1.28627 * (0.77745 * chargeOn contacts + chargeOn square - 0.00034440519)) := by
  refine Uneven.signed_remainder.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [unused]
  have hp := ReturnedStrip.post_price Uneven.compatible.1 Uneven.compatible.2
  change chargeOn (AllSlabs.otherEntries \ combinedRows) - 0.000544226421 ≤ _
  linarith only [hp,contact_debit]

theorem endpoint_of_weighted
    (h : 0.77745 * chargeOn contacts + chargeOn square ≤ 0.00034440519) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply Uneven.endpoint_of_short_and_heavy
  rw [← Uneven.balance_exact]
  linarith only [contact_debit,h]

end
end Aperanton.WilsonHaarContraction4D.Rooted
