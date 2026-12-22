/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CyclesOfTheLengthsFourSixAndEightHaveDifferentSetsOfLinks4D
import Aperanton.FloorOfTheWeightedSecondMomentsOfTheCyclesOfTheLengthsFourAndSix4D

/-!
# The floor of the weighted second moments of the cycles of the lengths four, six and eight

## What it binds
`descsO`, `good_of_mem_descsO`, `shape_of_mem_descsO`, `count_descsO_three`,
`count_descsO_four`, `count_descsO_five` of the cycles of the length eight; `fam8`,
`fam8_nodup` of the different sets of links; `floor_le`, `su2_integral_walk_sq_ge_total`,
`level_one_window_ge` of the floor of the lengths four and six (root 2055); `qTot` of root
2047.

## The statement it supplies
For SU(2) at Wilson's weight on the slice of side four with `0.32956 ≤ β ≤ 0.32957`, `t` the
level of the spin one half and `q = qTot β` the total of the slice:

    0.23024 · q   ≤   ∑_{g ∈ fam8}  t^{|g|} ∫ χ(g)² dν

(`floor8_le`): the floor `0.21185` of the lengths four and six, and for the 8448, 23232 and
7680 cycles of the length eight with three, four and five free links the lower ends
`1 − 3 (0.2035)^k` at the level `0.1618759`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: the floor of what the index set takes away from the mean of
the diagonal of the layer in `centred_le_of_expansion_posType` (root 2026), with the length
eight in the index set.

## What it proves
* `m2_oct_ge`: the lower end of the second moment of a cycle of the length eight of the list.
* `sum_descsO_by_free`: a sum over the 39360 cycles of a function of the number of the free
  links.
* `floor8_le`: the statement.

## From which hypotheses
The window `32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.FloorOfTheFamilyEight4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.CyclesFourSixEightDifferent4D
open Aperanton.FloorOfTheFamilyFourSix4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulFF8 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- **The second moment of a cycle of the length eight of the list** is at least
`1 − 3 (0.2035)^k` times the total, with `k` the number of its free links. -/
theorem m2_oct_ge {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {d : Desc}
    (hd : d ∈ descsO) :
    (1 - 3 * (2035 / 10000) ^ d.fr.length) * qTot β ≤
      ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) := by
  have hg := good_of_mem_descsO hd
  have hnd : (((walkD d).map Prod.fst).filter (· ∈ freeD d)).Nodup :=
    (nodup_links_walkD hg).filter _
  have h := su2_integral_walk_sq_ge_total even_side hβ1 hβ2 (mutuallyFree_freeD hg) hnd
    (fun e he ↦ freeD_subset he)
  rw [card_freeD hg] at h
  exact h

/-- A sum over a list of a function of a number that is three, four or five at every member is
the sum of the three values with the numbers of the members. -/
theorem sum_map_of_three_four_five {α : Type*} (k : α → ℕ) (F : ℕ → ℝ) :
    ∀ l : List α, (∀ a ∈ l, k a = 3 ∨ k a = 4 ∨ k a = 5) →
      (l.map fun a ↦ F (k a)).sum =
        ((l.filter fun a ↦ k a == 3).length : ℝ) * F 3 +
          ((l.filter fun a ↦ k a == 4).length : ℝ) * F 4 +
          ((l.filter fun a ↦ k a == 5).length : ℝ) * F 5
  | [], _ => by simp
  | a :: l, h => by
      have ih := sum_map_of_three_four_five k F l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      rw [List.map_cons, List.sum_cons, ih]
      rcases h a (List.mem_cons.mpr (Or.inl rfl)) with h3 | h4 | h5
      · simp only [List.filter_cons, h3, beq_self_eq_true, ite_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, show ((3 : ℕ) == 4) = false from rfl,
          show ((3 : ℕ) == 5) = false from rfl, Bool.false_eq_true, ite_false]
        ring
      · simp only [List.filter_cons, h4, beq_self_eq_true, ite_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, show ((4 : ℕ) == 3) = false from rfl,
          show ((4 : ℕ) == 5) = false from rfl, Bool.false_eq_true, ite_false]
        ring
      · simp only [List.filter_cons, h5, beq_self_eq_true, ite_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, show ((5 : ℕ) == 3) = false from rfl,
          show ((5 : ℕ) == 4) = false from rfl, Bool.false_eq_true, ite_false]
        ring

/-- **The sum of a function of the number of the free links over the cycles of the length
eight of the list**: 8448 have three free links, 23232 have four, 7680 have five. -/
theorem sum_descsO_by_free (F : ℕ → ℝ) :
    (descsO.map fun d ↦ F d.fr.length).sum = 8448 * F 3 + 23232 * F 4 + 7680 * F 5 := by
  rw [sum_map_of_three_four_five (fun d : Desc ↦ d.fr.length) F descsO
    fun d hd ↦ (shape_of_mem_descsO hd).2, count_descsO_three, count_descsO_four,
    count_descsO_five]
  norm_num

/-- **The floor of the weighted second moments with the length eight.** For SU(2) at Wilson's
weight on the slice of side four with `0.32956 ≤ β ≤ 0.32957`: the sum over the 42160 walks of
the lengths four, six and eight of the level of the spin one half to the power of the length
times the second moment is at least `0.23024` times the total of the slice. -/
theorem floor8_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    23024 / 100000 * qTot β ≤
      ∑ g ∈ fam8.toFinset, spinLevel 1 β ^ g.length *
        ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) := by
  have ht : (1618759 / 10000000 : ℝ) ≤ spinLevel 1 β := level_one_window_ge hβ1
  have hq := qTot_nonneg β
  have hτ0 : (0 : ℝ) ≤ 1618759 / 10000000 := by norm_num
  -- the two families as lists
  have e4 : ∑ g ∈ fam.toFinset, spinLevel 1 β ^ g.length *
        ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) =
      (descs.map fun d ↦ spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4)).sum := by
    rw [List.sum_toFinset _ fam_nodup, fam, List.map_map]
    rfl
  have e8 : ∑ g ∈ fam8.toFinset, spinLevel 1 β ^ g.length *
        ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) =
      (descs.map fun d ↦ spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4)).sum +
      (descsO.map fun d ↦ spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4)).sum := by
    rw [List.sum_toFinset _ fam8_nodup, fam8, descs8, List.map_append, List.map_append,
      List.sum_append, List.map_map, List.map_map]
    rfl
  have hold := floor_le hβ1 hβ2
  rw [e4] at hold
  -- the cycles of the length eight
  have hO : ∀ d ∈ descsO,
      (1618759 / 10000000) ^ 8 * ((1 - 3 * (2035 / 10000) ^ d.fr.length) * qTot β) ≤
      spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) := by
    intro d hd
    have hm := m2_oct_ge hβ1 hβ2 hd
    have h0 : (0 : ℝ) ≤ (1 - 3 * (2035 / 10000) ^ d.fr.length) * qTot β := by
      refine mul_nonneg ?_ hq
      rcases (shape_of_mem_descsO hd).2 with h | h | h <;> rw [h] <;> norm_num
    rw [length_walkD_of_mem_descsO hd]
    exact mul_le_mul (pow_le_pow_left₀ hτ0 ht 8) hm h0 (pow_nonneg (hτ0.trans ht) 8)
  have sO := sum_map_ge hO
  rw [sum_descsO_by_free fun k ↦
    (1618759 / 10000000 : ℝ) ^ 8 * ((1 - 3 * (2035 / 10000) ^ k) * qTot β)] at sO
  rw [e8]
  have key : (1839 / 100000 : ℝ) * qTot β ≤
      8448 * ((1618759 / 10000000 : ℝ) ^ 8 * ((1 - 3 * (2035 / 10000) ^ 3) * qTot β)) +
        23232 * ((1618759 / 10000000 : ℝ) ^ 8 * ((1 - 3 * (2035 / 10000) ^ 4) * qTot β)) +
        7680 * ((1618759 / 10000000 : ℝ) ^ 8 * ((1 - 3 * (2035 / 10000) ^ 5) * qTot β)) := by
    have e : 8448 * ((1618759 / 10000000 : ℝ) ^ 8 * ((1 - 3 * (2035 / 10000) ^ 3) * qTot β)) +
        23232 * ((1618759 / 10000000 : ℝ) ^ 8 * ((1 - 3 * (2035 / 10000) ^ 4) * qTot β)) +
        7680 * ((1618759 / 10000000 : ℝ) ^ 8 * ((1 - 3 * (2035 / 10000) ^ 5) * qTot β)) =
        (8448 * ((1618759 / 10000000 : ℝ) ^ 8 * (1 - 3 * (2035 / 10000) ^ 3)) +
          23232 * ((1618759 / 10000000 : ℝ) ^ 8 * (1 - 3 * (2035 / 10000) ^ 4)) +
          7680 * ((1618759 / 10000000 : ℝ) ^ 8 * (1 - 3 * (2035 / 10000) ^ 5))) *
          qTot β := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) hq
  linarith

end

end Aperanton.FloorOfTheFamilyEight4D
