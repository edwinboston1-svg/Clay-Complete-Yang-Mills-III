/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThePhysicalPredictionsBehindEveryEntryOfTheWilsonSkewAndHingeTable4D

/-!
# Ordered cost of every edge-disjoint skew and two-face strip

The reverse term is included exactly at a hinge read. Pass from a tag
to a physical assignment by a right inverse on the listed strips, then
translate its base to the frame used in the table. This upper sum needs
injectivity only. All entries outside the directed set and the entire
remaining deep square stay in the hypothesis of the endpoint theorem.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace Aperanton.WilsonHaarContraction4D.DisjointSkew
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.SkewFrame (origin picked)
open Aperanton.WilsonHaarContraction4D.SkewTable
open Aperanton.WilsonHaarContraction4D.SkewCost (price covered_row read_iff)
open Aperanton.WilsonHaarContraction4D.HingePrediction (multiplicity directed_sum)
open Aperanton.WilsonHaarContraction4D.HingeRows (forwardSet directed skewRows exact_split)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (signedStrip signedStrip_eq chargeOn)
open Aperanton.WilsonHaarContraction4D.Rooted (contacts square)
open Aperanton.WilsonHaarContraction4D.RepeatedRows (weight sixUp endpoint_of_sixUp)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private chooseTag sides from Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D
open private sixAt from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
noncomputable section
local notation "J" => descChoice 11
local notation "R" => ((0.23527:ℝ)^12 / 100000000)

private theorem named {s : Pattern} (hs : s ∈ signedStrip) :
    s = TwoReturns.index (pack (chooseTag s)) := by
  classical
  rw [signedStrip_eq] at hs
  rw [pack_index]
  rw [chooseTag,dite_eq_left hs]
  exact Classical.choose_spec (StripCover.covered hs)

private theorem names_hinge (s : Pattern) :
    HingeRows.hinge s = hinge (pack (chooseTag s)) := by
  unfold HingeRows.hinge
  cases chooseTag s <;> rfl

def rel (d : Desc) (s : Pattern) := move (-origin d) (chooseTag s)

theorem injective (d : Desc) : Set.InjOn (rel d) (↑signedStrip : Set Pattern) := by
  intro s hs t ht he
  have heq := move_inj (-origin d) he
  exact (named hs).trans ((congrArg (fun z ↦ TwoReturns.index (pack z)) heq).trans (named ht).symm)

def debit (k s : Pattern) : ℝ :=
  if Disjoint (support k) (support s) then
    HingePrediction.multiplicity (k, s) * actualCell k s else 0

theorem per_entry {d : Desc} {s : Pattern} (hd : d ∈ sixAt 3) (hs : s ∈ signedStrip) :
    debit (J d) s ≤ R * (entry d.mvs (rel d s) : ℝ) := by
  classical
  unfold debit
  split
  · next hh =>
    have hv := hh
    rw [named hs] at hv
    have ho := covered_row hv
    have hp := price hd hv
    unfold HingeTariff.Costs at hp
    rw [← named hs] at hp
    have hu := funded (picked hd) ho
    rw [rel,entry]
    rw [ite_eq_left ho,ite_eq_left hu,HingePrediction.multiplicity]
    rw [names_hinge]
    by_cases h : hinge (pack (chooseTag s)) ∈ support (J d)
    · rw [ite_eq_left h,ite_eq_left ((read_iff d _).mpr h)]
      push_cast
      linarith only [hp]
    rw [ite_eq_right h,ite_eq_right (mt (read_iff d _).mp h),one_mul]
    exact hp
  positivity

theorem per_row {k : Pattern} (hk : k ∈ skewRows) :
    (∑ s ∈ signedStrip, debit k s) ≤ R * 727804410 := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  classical
  have hn : (∑ s ∈ signedStrip, entry d.mvs (rel d s)) ≤ 727804410 := by
    rw [← Finset.sum_image (f := entry d.mvs) (injective d)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ ↦ Nat.zero_le _)).trans (SkewTable.row (picked hd))
  refine (Finset.sum_le_sum fun s hs ↦ per_entry hd hs).trans ?_
  rw [← Finset.mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)

set_option maxHeartbeats 8000000 in
-- Evaluate the filtered six-step list before the pattern quotient.
theorem size_bound : skewRows.card ≤ 256 := by
  rw [skewRows,keys]
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  decide +kernel

theorem ordered : chargeOn directed ≤ R * 186317928960 := by
  classical
  rw [directed_sum,forwardSet,Finset.sum_filter,Finset.sum_product]
  change (∑ k ∈ skewRows, ∑ s ∈ signedStrip, debit k s) ≤ _
  refine (Finset.sum_le_sum fun k hk ↦ per_row hk).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (skewRows.card:ℝ) ≤ 256 := by exact_mod_cast size_bound
  exact (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ R * 727804410)).trans_eq
    (by norm_num)

theorem directed_upper : chargeOn directed < 0.000053586240 :=
  ordered.trans_lt HingeTariff.strict_threshold.1

/-- No other strip or diagonal estimate is added on this domain. -/
def unpriced := weight (sixUp contacts \ directed) (sixUp square)

theorem with_square :
    weight (sixUp contacts) (sixUp square) = 0.77745 * chargeOn directed + unpriced := by
  rw [exact_split,unpriced]
  have hu : chargeOn directed =
      chargeOn HingeRows.forwardSet + chargeOn HingeRows.reverseSet :=
    Finset.sum_union HingeRows.no_duplicate
  rw [hu]

theorem endpoint_of_remaining (h : unpriced ≤ 0.00027833356) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_sixUp
  rw [with_square]
  linarith only [h,ordered,HingeTariff.strict_threshold.2]

end
end Aperanton.WilsonHaarContraction4D.DisjointSkew
