import Aperanton.TheReversedStripAndSmallWeightsInTheOrderedWilsonRemainder4D
import Aperanton.AllTheParallelWindingRowsOfTheUnshiftedWilsonTransfer4D
import Aperanton.TheEightFoldedNeighboursOfAPlaquetteInTheSignedWilsonSquare4D

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
open Aperanton.WilsonHaarContraction4D
open Aperanton.WilsonHaarContraction4D.ReturnedStrip
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.RaisedWilsonPairs4D (taylorTotal taylorTotal_error)
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.SixEightExchange
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.DirectedRows
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (rest doubleRows double_swap)
open Aperanton.WilsonHaarContraction4D.PrivateBond (strip)
open Aperanton.WilsonHaarContraction4D.StripCover (paid partners leftover misses)
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D (layerOf)
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "T" => middleList 194

example (X : Ω) :
    layerOf SU2Group Λ endpointPlane X X ≤ (1.63 * 1.365 : ℝ)^96 :=
  gauge_bound X

example {m : Pattern} (hm : m ∈ T) (h : 178 ≤ labelDegree m) :
    m ∈ light :=
  light_of_degree hm h

example : chargeOn lightPairs ≤ 0.00000041 :=
  light_price

example (m n : Pattern) :
    (m, n) ∈ reversePairs ↔ n ∈ signedStrip ∧ m ∈ heavy ∧ (m, n) ∈ rest ∧ misses n m :=
  reverse_iff m n

example :
    chargeOn reversePairs ≤ 0.01064683 * Real.sqrt (pairAmount heavy heavy) :=
  reverse_price

example {S : Finset (Pattern × Pattern)} (hs : S ⊆ AllSlabs.otherEntries)
    (ht : ∀ m n, (m, n) ∈ S → m ∈ signedStrip ∧ n ∈ signedStrip)
    (h : chargeOn (afterStrip S) ≤ 0.00024432) :
    chargeOn (AllSlabs.otherEntries \ S) ≤ 0.00041118730 :=
  tail_sufficient hs ht h

example : amount = balance + pairAmount heavy heavy :=
  square_exact

example :
    0.04884517 * (0.409 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * AllSlabs.surplus) + vacuum ^ 2 * loss 0.409) ≤
      0.059492 * 1.409 * (vacuum ^ 2 * sliceTotal ^ 4) *
      (amount + 0.01064683 * Real.sqrt (pairAmount heavy heavy) - 0.000124245552) :=
  signed_net

example
    (h : balance + pairAmount heavy heavy +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) ≤ 0.000124245552) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) :=
  endpoint_of_net h

example (h : StripCover.unpaid ≤ 0.00012736861) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) :=
  endpoint_of_strip h

example : (1.008126976129 : ℝ)^2 ≤ 3176/3125 := by norm_num
set_option maxHeartbeats 2400000 in
-- Check the exact rational powers or the signed transfer with its full normalizers.
example : 2 * (((1.63 * 1.365 : ℝ)^96 / 1.124^192) *
    (0.23527^178 * (1.0000002 * 2.66^192))) ≤ 0.00000041 := by norm_num
set_option maxHeartbeats 2400000 in
-- Check the exact rational powers or the signed transfer with its full normalizers.
example : 0.00000040 < 2 * (((1.63 * 1.365 : ℝ)^96 / 1.124^192) *
    (0.23527^178 * (1.0000002 * 2.66^192))) := by norm_num
example : 0.00012736861 - 0.000002713058 - (0.00000041 : ℝ) = 0.000124245552 := by
  norm_num
example : (0.00004940 : ℝ) ≤ 0.0070293^2 ∧
    0.00004940 + (0.01064683 : ℝ) * 0.0070293 ≤ 0.000124245552 := by norm_num

example (h : TwoReturns.tailAmount ≤ 0.000604327) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) :=
  Folded.endpoint_of_paid_tail h

-- The second import is the committed 3246 consumer, at
-- 17cbee0e8fc540b84d30e9bfc3810c43d0d53c9d. Its price replaces the older one.
namespace Aperanton.WilsonHaarContraction4D.ReturnedStripCheck

theorem same_strip : ∀ m n, (m, n) ∈ TwoReturns.selected → m ∈ signedStrip ∧ n ∈ signedStrip := by
  intro m n h
  rw [signedStrip_eq]
  rw [TwoReturns.selected_iff] at h
  exact h.1

theorem exact_after :
    TwoReturns.tailAmount =
        chargeOn (afterStrip TwoReturns.selected) +
        (chargeOn lightPairs + chargeOn reversePairs) ∧
      pairAmount heavy heavy ≤ chargeOn (afterStrip TwoReturns.selected) :=
  post_strip TwoReturns.included same_strip

set_option maxHeartbeats 2400000 in
-- Check the exact rational powers or the signed transfer with its full normalizers.
theorem signed_after :
    0.05991317 * (0.525 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * AllSlabs.surplus) + vacuum ^ 2 * loss 0.525) ≤
      0.07056 * 1.525 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (chargeOn (afterStrip TwoReturns.selected) +
          0.01064683 * Real.sqrt (pairAmount heavy heavy) - 0.00041077730) := by
  have hh : TwoReturns.tailAmount ≤ chargeOn (afterStrip TwoReturns.selected) +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) + 0.00000041 :=
    post_price TwoReturns.included same_strip
  exact ParallelRows.signed_return.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity))

set_option maxHeartbeats 2400000 in
-- Check the exact rational powers or the signed transfer with its full normalizers.
theorem target_after
    (h : chargeOn (afterStrip TwoReturns.selected) +
        0.01064683 * Real.sqrt (pairAmount heavy heavy) ≤ 0.00041077730) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply ParallelRows.endpoint_of_paid_tail
  have hh : TwoReturns.tailAmount ≤ chargeOn (afterStrip TwoReturns.selected) +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) + 0.00000041 :=
    post_price TwoReturns.included same_strip
  linarith only [hh,h]

theorem target_single (h : chargeOn (afterStrip TwoReturns.selected) ≤ 0.00024432) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) :=
  ParallelRows.endpoint_of_paid_tail (tail_sufficient TwoReturns.included same_strip h)

-- Root 3249 at fb186c03c813ed81a392b04f88ce01c95b0049e4 replaces the
-- four-walk square again, with no change to the directed tail.
set_option maxHeartbeats 2400000 in
-- Check the exact rational powers or the signed transfer with its full normalizers.
theorem signed_folded :
    0.06605317 * (0.598 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * AllSlabs.surplus) + vacuum ^ 2 * loss 0.598) ≤
      0.0767 * 1.598 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (chargeOn (afterStrip TwoReturns.selected) +
          0.01064683 * Real.sqrt (pairAmount heavy heavy) - 0.000603917) := by
  have hh : TwoReturns.tailAmount ≤ chargeOn (afterStrip TwoReturns.selected) +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) + 0.00000041 :=
    post_price TwoReturns.included same_strip
  exact Folded.signed_return.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity))

set_option maxHeartbeats 2400000 in
-- Check the exact rational powers or the signed transfer with its full normalizers.
theorem target_folded
    (h : chargeOn (afterStrip TwoReturns.selected) +
        0.01064683 * Real.sqrt (pairAmount heavy heavy) ≤ 0.000603917) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply Folded.endpoint_of_paid_tail
  have hh : TwoReturns.tailAmount ≤ chargeOn (afterStrip TwoReturns.selected) +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) + 0.00000041 :=
    post_price TwoReturns.included same_strip
  linarith only [hh,h]

set_option maxHeartbeats 2400000 in
-- Check the exact rational powers or the signed transfer with its full normalizers.
theorem single_folded (h : chargeOn (afterStrip TwoReturns.selected) ≤ 0.00039287) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hr : Real.sqrt (pairAmount heavy heavy) ≤ 0.019821 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,(exact_after.2.trans h).trans (by norm_num)⟩
  apply target_folded
  linarith only [hr,h]

end Aperanton.WilsonHaarContraction4D.ReturnedStripCheck

#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.gauge_bound
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.diagonal_bound_at
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.trace_bound
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.chargeOn
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.charge_nonneg
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.charge_mono
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.rectangle_charge
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.conditional_charge
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.link_charge
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.light
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.heavy
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.light_of_degree
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.heavy_range
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.light_of_repetitions
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.light_column
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.corridor
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.lightFirst
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.lightSecond
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.lightPairs
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.light_disjoint
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.light_subset
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.light_price
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.signedStrip
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.signedStrip_eq
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.paid_iff
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.leftover_iff
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.reversePairs
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.reverse_eq
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.reverse_iff
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.reverse_subset
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.reverse_exact
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.reverse_price
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.light_reverse_disjoint
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.excluded
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.fresh
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.pending
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.amount
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.account
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.long_pair
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.short_contact
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.balance
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.square_exact
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.net_price
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.signed_net
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.endpoint_of_strip
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.endpoint_of_net
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.endpoint_of_amount
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.afterStrip
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.strip_subset
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.post_strip
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.post_price
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStrip.tail_sufficient
#print axioms Aperanton.WilsonHaarContraction4D.JointTransfer.density_row
#print axioms Aperanton.WilsonHaarContraction4D.JointTransfer.repeat_cap
#print axioms Aperanton.WilsonHaarContraction4D.RefreshChoice.grouped_exact
#print axioms Aperanton.WilsonHaarContraction4D.WilsonLinkMoments.total_eq
#print axioms Aperanton.WilsonHaarContraction4D.PlanarDifference.strip_price
#print axioms Aperanton.WilsonHaarContraction4D.DirectedRows.swap_surviving
#print axioms Aperanton.WilsonHaarContraction4D.AllSlabs.signed_slabs
#print axioms Aperanton.WilsonHaarContraction4D.AllSlabs.once_only
#print axioms Aperanton.WilsonHaarContraction4D.AllSlabs.pay_diagonal
#print axioms Aperanton.WilsonHaarContraction4D.AllSlabs.signed_after_diagonal
#print axioms Aperanton.WilsonHaarContraction4D.TwoReturns.selected_iff
#print axioms Aperanton.WilsonHaarContraction4D.TwoReturns.included
#print axioms Aperanton.WilsonHaarContraction4D.TwoReturns.directed_price
#print axioms Aperanton.WilsonHaarContraction4D.ParallelRows.four_walks
#print axioms Aperanton.WilsonHaarContraction4D.ParallelRows.signed_return
#print axioms Aperanton.WilsonHaarContraction4D.ParallelRows.endpoint_of_paid_tail
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStripCheck.same_strip
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStripCheck.exact_after
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStripCheck.signed_after
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStripCheck.target_after
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStripCheck.target_single
#print axioms Aperanton.WilsonHaarContraction4D.Folded.four_walks
#print axioms Aperanton.WilsonHaarContraction4D.Folded.signed_return
#print axioms Aperanton.WilsonHaarContraction4D.Folded.endpoint_of_paid_tail
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStripCheck.signed_folded
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStripCheck.target_folded
#print axioms Aperanton.WilsonHaarContraction4D.ReturnedStripCheck.single_folded
