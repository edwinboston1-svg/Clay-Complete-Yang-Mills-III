/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SumOverThePairsOfACycleOfTheLengthEightAndAMemberOfTheLengthsFourAndSix4D
import Aperanton.SumOverThePairsOfTwoCyclesOfTheLengthEightByTheCyclesThroughALink4D
import Aperanton.CyclesOfTheLengthsFourSixAndEightHaveDifferentSetsOfLinks4D

/-!
# The sum over the pairs of the cycles of the lengths four, six and eight

## What it binds
`cross_eq` of the sum over the pairs of a cycle of the length eight and a member of the lengths
four and six; `oo_sum_le` of the sum over the pairs of two cycles of the length eight;
`pairX_le`, `pairX_le'` of the ceilings with a cycle of the length eight; `fam8`, `fam8_nodup`
of the different sets of links; `pair_sum_le`, `lsum`, `lsum_comm`, `sum_map_le_lsum` of the
sum over the pairs of the lengths four and six (root 2053); `fam`, `fam_nodup`, `descs`,
`walkD` of root 2045; `descsO`, `descs8` of the cycles of the length eight; `entry`, `qTot` of
root 2047.

## The statement it supplies
For SU(2) at Wilson's weight on the slice of side four with `0.32956 ≤ β ≤ 0.32957`, `t` the
level of the spin one half and `q = qTot β`:

    ∑_{g, g′ ∈ fam8}  t^{|g|} t^{|g′|} · entry β g g′   ≤   P / 10⁴⁴ · q⁴,
    P = 105302386954096038779751460818207629220352

(`pair_sum8_le`; `P / 10⁴⁴` is `1.05302… · 10⁻³`), and the square root of the sum is at most
`0.03246 q²` (`sqrt_pair_sum8_le`). Here `fam8` holds the 42160 walks of the lengths four, six
and eight.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: this is the sum over the pairs of the index set in
`centred_le_of_expansion_posType` (root 2026) with the length eight in the index set.

## What it proves
`P` is the number `82463065558009846608612696096898126963200` of root 2053 for the lengths four
and six, plus twice the number `7839952444065563266698538905934565215232` of `cross_eq` for a
cycle of the length eight and a member of the lengths four and six, plus the number
`7159416507955065637741686909440371826688` of `oo_sum_le` for two cycles of the length eight.

## From which hypotheses
The window `32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PairSumEight4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D
open Aperanton.PairSumFourSix4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.PairCeilingsEight4D
open Aperanton.CyclesFourSixEightDifferent4D
open Aperanton.CrossSumEight4D
open Aperanton.OctagonPairsSum4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulPS8 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- **The sum over the pairs of the cycles of the lengths four, six and eight.** For SU(2) at
Wilson's weight on the slice of side four with `0.32956 ≤ β ≤ 0.32957`: the sum over the pairs
of the 42160 walks of the weights of the two lengths times the entries is at most
`P / 10⁴⁴` times the fourth power of the total of the slice. -/
theorem pair_sum8_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    ∑ g ∈ fam8.toFinset, ∑ g' ∈ fam8.toFinset,
        spinLevel 1 β ^ g.length * spinLevel 1 β ^ g'.length * entry β g g' ≤
      105302386954096038779751460818207629220352 / 10 ^ 44 * qTot β ^ 4 := by
  -- sums over the two families as sums over the lists
  have e4 : ∀ F : List (Step M4) → ℝ,
      ∑ g ∈ fam.toFinset, F g = (descs.map fun d ↦ F (walkD d)).sum := by
    intro F
    rw [List.sum_toFinset F fam_nodup, fam, List.map_map]
    rfl
  have e8 : ∀ F : List (Step M4) → ℝ, ∑ g ∈ fam8.toFinset, F g =
      (descs.map fun d ↦ F (walkD d)).sum + (descsO.map fun d ↦ F (walkD d)).sum := by
    intro F
    rw [List.sum_toFinset F fam8_nodup, fam8, descs8, List.map_append, List.map_append,
      List.sum_append, List.map_map, List.map_map]
    rfl
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  -- the pairs of the lengths four and six
  have b1 := pair_sum_le hβ1 hβ2
  simp only [e4] at b1
  -- a member of the lengths four and six with a cycle of the length eight
  have key2 : ∀ d ∈ descs,
      (descsO.map fun d' ↦ spinLevel 1 β ^ (walkD d).length *
        spinLevel 1 β ^ (walkD d').length * entry β (walkD d) (walkD d')).sum ≤
        ((lsum (fun d' ↦ pairX d' d) descsO : ℕ) : ℝ) * (qTot β ^ 4 / 10 ^ 44) := by
    intro d hd
    refine sum_map_le_lsum _ _ _ descsO fun d' hd' ↦ ?_
    refine (pairX_le' hβ1 hβ2 hd' hd).trans (le_of_eq ?_)
    ring
  have b2 := sum_map_le_lsum _ _ _ descs key2
  have hc : lsum (fun d ↦ lsum (fun d' ↦ pairX d' d) descsO) descs =
      lsum (fun d' ↦ lsum (fun d ↦ pairX d' d) descs) descsO :=
    lsum_comm (fun d d' ↦ pairX d' d) descsO descs
  rw [hc, cross_eq] at b2
  -- a cycle of the length eight with a member of the lengths four and six
  have key3 : ∀ d ∈ descsO,
      (descs.map fun d' ↦ spinLevel 1 β ^ (walkD d).length *
        spinLevel 1 β ^ (walkD d').length * entry β (walkD d) (walkD d')).sum ≤
        ((lsum (fun d' ↦ pairX d d') descs : ℕ) : ℝ) * (qTot β ^ 4 / 10 ^ 44) := by
    intro d hd
    refine sum_map_le_lsum _ _ _ descs fun d' hd' ↦ ?_
    refine (pairX_le hβ1 hβ2 hd hd').trans (le_of_eq ?_)
    ring
  have b3 := sum_map_le_lsum _ _ _ descsO key3
  rw [cross_eq] at b3
  -- two cycles of the length eight
  have b4 := oo_sum_le hβ1 hβ2
  -- the sum over the union as the four blocks
  simp only [e8]
  rw [List.sum_map_add, List.sum_map_add]
  push_cast at b2 b3
  linarith

/-- **The square root of the sum over the pairs** is at most `0.03246` times the square of the
total of the slice. -/
theorem sqrt_pair_sum8_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    Real.sqrt (∑ g ∈ fam8.toFinset, ∑ g' ∈ fam8.toFinset,
        spinLevel 1 β ^ g.length * spinLevel 1 β ^ g'.length * entry β g g') ≤
      3246 / 100000 * qTot β ^ 2 := by
  have h := pair_sum8_le hβ1 hβ2
  have hq := qTot_nonneg β
  have h4 : (0 : ℝ) ≤ qTot β ^ 4 := pow_nonneg hq 4
  have h2 : (105302386954096038779751460818207629220352 : ℝ) / 10 ^ 44 * qTot β ^ 4 ≤
      (3246 / 100000 * qTot β ^ 2) ^ 2 := by
    have e : (3246 / 100000 * qTot β ^ 2) ^ 2 = (3246 / 100000 : ℝ) ^ 2 * qTot β ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) h4
  calc Real.sqrt _ ≤ Real.sqrt ((3246 / 100000 * qTot β ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt (h.trans h2)
    _ = 3246 / 100000 * qTot β ^ 2 := Real.sqrt_sq (by positivity)

end

end Aperanton.PairSumEight4D
