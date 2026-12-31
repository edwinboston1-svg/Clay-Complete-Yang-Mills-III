/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheCorrelationRowsOfTheListedWilsonWalksAndAllUnlistedOrders4D

/-!
# A length-sensitive bound for the listed covariance square

Charge both unequal length orders to the six-step row. Use the actual
polynomial variance floor of its private link and the three free links
of an octagon. No spectral assumption enters the discount.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.ListedFrame
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.WilsonHaarContraction4D.JointDiagonal (listedCycles secondPrice walk_degree
  diagonal_bound readWalk)
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.PrivateBond (regression)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private shape oct_entry in_eights eights eight_bound from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private spec v a f diagonal two_orders side swap vp nonneg from
  Aperanton.TheCorrelationRowsOfTheListedWilsonWalksAndAllUnlistedOrders4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)

private lemma six_floor {m : Pattern} (hm : m ∈ listedCycles) (hc : (support m).card = 6) :
    0.23526 ^ 6 * 0.529 ≤ a m := by
  have hg := (spec hm).2.1
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _
    (show (walkD (representative m)).map Prod.fst ≠ [] by simpa using walkD_ne_nil hg)
  have hl : 0.529 ≤ v m := by
    simpa [v,f] using regression hg e he
      (show Continuous (fun _ : Ω ↦ (0:ℝ)) from continuous_const) (fun _ _ ↦ rfl) 0
  have hh := walk_degree hg
  have hdeg : labelDegree m = 6 := calc
    _ = labelDegree (binary (support m)) := congrArg labelDegree (shape hm).1.symm
    _ = 6 := (binary_degree _).trans hc
  rw [← (spec hm).1,hdeg] at hh
  rw [a,← hh]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) fundamental_window.1 _) hl
    (by norm_num) (by positivity)

private lemma eight_ceiling {m : Pattern} (hm : m ∈ listedCycles)
    (hc : (support m).card = 8) : a m ≤ 0.23527 ^ 8 * secondPrice 3 := by
  apply le_of_sq_le_sq _ (by norm_num [secondPrice])
  rw [← diagonal hm]
  exact oct_entry (in_eights hm hc)

theorem cross_discount {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles)
    (hs : (support m).card = 6) (ht : (support n).card = 8) :
    2 * actualCell m n ≤ 0.233 * actualCell m m * corr m n ^ 2 := by
  have h₁ := six_floor hm hs
  have h₂ := eight_ceiling hn ht
  have h : 2 * a n ≤ 0.233 * a m := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 0.233),
      show 2 * (0.23527 ^ 8 * secondPrice 3) ≤ 0.233 * (0.23526 ^ 6 * 0.529) by
        norm_num [secondPrice]]
  rw [price hm hn,diagonal hm]
  have ha : 0 ≤ a m := le_trans (by norm_num) h₁
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg ha (sq_nonneg (corr m n)))]

def multiplier (m n : Pattern) : ℝ :=
  if (support m).card = (support n).card then 1
  else if (support m).card = 6 then 0.233 else 0

def testRow (m : Pattern) := ∑ n ∈ listedCycles, multiplier m n * corr m n ^ 2

private def part (m n : Pattern) := actualCell m m * (multiplier m n * corr m n ^ 2)

private lemma debit {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles) :
    2 * actualCell m n ≤ part m n + part n m := by
  rcases (shape hm).2 with hs|hs <;> rcases (shape hn).2 with ht|ht
  · simpa only [part,multiplier,hs,ht,ite_true,one_mul,side] using two_orders hm hn
  · have h := cross_discount hm hn hs ht
    norm_num [part,multiplier,hs,ht]
    linarith only [h]
  · have h := cross_discount hn hm ht hs
    rw [actualCell_comm]
    norm_num [part,multiplier,hs,ht]
    linarith only [h]
  · simpa only [part,multiplier,hs,ht,ite_true,one_mul,side] using two_orders hm hn

theorem weighted_by_length :
    pairAmount listedCycles listedCycles ≤
      ∑ m ∈ listedCycles, actualCell m m * testRow m := by
  have h := Finset.sum_le_sum (s := listedCycles) fun m hm ↦
    Finset.sum_le_sum (s := listedCycles) fun n hn ↦ debit hm hn
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (s := listedCycles) (t := listedCycles) (f := fun m n ↦ part n m)] at h
  unfold testRow
  simp only [Finset.mul_sum]
  change pairAmount listedCycles listedCycles ≤ ∑ m ∈ listedCycles, ∑ n ∈ listedCycles, part m n
  unfold pairAmount
  linarith only [h]

theorem two_and_sixty_five
    (h₆ : ∀ m ∈ listedCycles, (support m).card = 6 → testRow m ≤ 2)
    (h₈ : ∀ m ∈ listedCycles, (support m).card = 8 → testRow m ≤ 65) :
    pairAmount listedCycles listedCycles ≤ 0.000458943177 := by
  classical
  let T := listedCycles.filter (fun m ↦ (support m).card = 8)
  have hsub : T ⊆ eights :=
    fun _ hm ↦ in_eights (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
  have ht : (∑ m ∈ T, actualCell m m) ≤ 0.000003864193 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ actualCell_nonneg m m)).trans
      eight_bound
  refine weighted_by_length.trans ?_
  have hx (m : Pattern) (hm : m ∈ listedCycles) :
      actualCell m m * testRow m ≤ 2 * actualCell m m +
        if (support m).card = 8 then 63 * actualCell m m else 0 := by
    rcases (shape hm).2 with hs|hs
    · rw [ite_eq_right (by omega),add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right (h₆ m hm hs) (actualCell_nonneg m m)
    · rw [ite_eq_left hs]
      linarith only [mul_le_mul_of_nonneg_left (h₈ m hm hs) (actualCell_nonneg m m)]
  refine (Finset.sum_le_sum hx).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum,← Finset.mul_sum]
  unfold T at ht
  linarith only [ht,diagonal_bound]

/-- All eight-to-six returns are included in the six-step tests. -/
theorem endpoint_by_length
    (h₆ : ∀ m ∈ listedCycles, (support m).card = 6 → testRow m ≤ 2)
    (h₈ : ∀ m ∈ listedCycles, (support m).card = 8 → testRow m ≤ 65)
    (hu : unlistedSquare ≤ 0.000060) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  have h := two_and_sixty_five h₆ h₈
  have hs := both_orders.trans (mul_le_mul h hu (nonneg _ _) (by norm_num))
  have hm : mixedOrder ≤ 0.000165941528 := by
    nlinarith only [hs]
  apply endpoint_of_band
  rw [exact_orders]
  linarith only [hm,hu,h]

end
end Aperanton.WilsonHaarContraction4D.ListedFrame
