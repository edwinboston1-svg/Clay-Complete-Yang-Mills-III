/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EveryClosedTrailOfFourStepsOnTheTorusOfSideFourIsASquareOrALine4D
import Aperanton.CeilingsOfTheEntriesOfThePairsOfTheCyclesOfTheLengthsFourAndSix4D

/-!
# The floor of the weighted second moments of the cycles of the lengths four and six

## What it binds
`descs`, `descsP`, `descsL`, `descsH`, `walkD`, `freeD`, `plaqD`, `fam` of the family of the
cycles of the lengths four and six; `qTot` of the ceilings of the entries;
`su2_abs_integral_spinChar_walk_le_rep` of root 2020; `su2_integral_square_moments_le` of root
2005; `spinLevel_one_ge`, `spinLevel_one_mono` of root 1999; `sum_descsH_by_free` of root 2050;
`spatW`, `wilsonP`, `sliceHaar3D`.

## The statement it supplies
For SU(2) at Wilson's weight on the slice of side four with `0.32956 ≤ β ≤ 0.32957`, `t` the
level of the spin one half and `q = qTot β` the total of the slice:

    0.21185 · q   ≤   ∑_{g ∈ fam}  t^{|g|} ∫ χ(g)² dν

(`floor_le`): the 192 squares at `1.0301`, the 48 lines at `1 − 3 (0.2035)⁴`, the 1152, 256 and
1152 cycles of the length six at `1 − 3 (0.2035)^k` for `k = 2, 3, 4` free links, and the level
at its lower end `0.1618759` on the window.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: in `centred_le_of_expansion_posType` (root 2026) the mean of
the diagonal of the remainder is the mean of the diagonal of the layer less the weighted second
moments of the index set, and this is the floor of what is taken away.

## What it proves
* `su2_integral_walk_sq_ge_total`: the second moment of a walk with a mutually free set `T` of
  its links is at least `1 − 3 (0.2035)^card T` times the total, on every slice of even sides.
* `level_one_window_ge`: `0.1618759 ≤ spinLevel 1 β` for `0.32956 ≤ β`.
* `m2_square_ge`, `m2_walk_ge`: the lower ends of the second moments of the members.
* `floor_le`: the statement.

## From which hypotheses
The window `32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
SU(2) at Wilson's weight; the slice `fun _ ↦ 2 * 2` from the section 2 on.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.FloorOfTheFamilyFourSix4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP ballot_tab
  su2_integral_square_moments_le)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.WalksThatRepeatLinks4D (su2_abs_integral_spinChar_walk_le_rep)
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D
open Aperanton.ClosedTrailsOfFourSteps4D (length_walkD_of_mem_descsP length_walkD_of_mem_descsL
  length_walkD_of_mem_descsH fr_length_of_mem_descsH sum_descsH_by_free)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulFFS (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The lower end of the second moment of a walk -/

section Walk

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The lower end of the second moment of a walk on the window of the first rung.** For a
walk whose links in the mutually free set `T` are different and that holds every link of `T`:
the integral of the square of the character along the walk against the weight of the slice is
at least `1 − 3 (0.2035) ^ card T` times the total. -/
theorem su2_integral_walk_sq_ge_total (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    (1 - 3 * (2035 / 10000) ^ T.card) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := by
  have hβ0 : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spinChar 2 (walkVal g V) :=
    (continuous_spinChar 2).comp (continuous_walkVal g)
  have h := su2_abs_integral_spinChar_walk_le_rep hM hβ0 2 hT hnd hTg (Φ := fun _ ↦ 1)
    continuous_const (fun _ _ _ _ ↦ rfl) (u := 2035 / 10000)
    (fun κ h0 h4 ↦ level_two_four_le h0 (by linarith))
  have h1 : |∫ V, spinChar 2 (walkVal g V) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      (2035 / 10000) ^ T.card * (((2 : ℕ) : ℝ) + 1) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    simpa only [mul_one, abs_one, one_mul] using h
  have h3 : (((2 : ℕ) : ℝ) + 1) = 3 := by norm_num
  rw [h3] at h1
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) :=
    hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦
      spinChar 2 (walkVal g V) * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    (hS.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) =
      ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        ∫ V, spinChar 2 (walkVal g V) * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V =
      spatW SU2Group (wilsonP χ β) V +
        spinChar 2 (walkVal g V) * spatW SU2Group (wilsonP χ β) V
    rw [charPlaq_sq_eq]
    ring
  have h' := (abs_le.mp h1).1
  rw [hsplit]
  linarith

end Walk

/-! ## Section 2. The level and the members on the slice of side four -/

/-- The level of the spin one half is at least `0.1618759` from `0.32956` on. -/
theorem level_one_window_ge {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) :
    1618759 / 10000000 ≤ spinLevel 1 β :=
  (spinLevel_one_ge (K := 14) (κ := 32956 / 100000) (ρ := 1618759 / 10000000) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])).trans
    (spinLevel_one_mono hβ1)

/-- **The second moment of a square of the family** is at least `1.0301` times the total. -/
theorem m2_square_ge {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {d : Desc}
    (hd : d ∈ descsP) :
    10301 / 10000 * qTot β ≤
      ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) := by
  have h := (su2_integral_square_moments_le even_side three_le_side hβ1 hβ2 (plaqD d)
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)).2.2.1
  simp only [walkVal_walkD_of_mem_descsP hd]
  unfold qTot
  simpa only [mul_one, one_mul] using h

/-- **The second moment of a member of the family** is at least `1 − 3 (0.2035)^k` times the
total, with `k` the number of its free links. -/
theorem m2_walk_ge {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {d : Desc}
    (hd : d ∈ descs) :
    (1 - 3 * (2035 / 10000) ^ d.fr.length) * qTot β ≤
      ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) := by
  have hg := good_of_mem hd
  have hnd : (((walkD d).map Prod.fst).filter (· ∈ freeD d)).Nodup :=
    (nodup_links_walkD hg).filter _
  have h := su2_integral_walk_sq_ge_total even_side hβ1 hβ2 (mutuallyFree_freeD hg) hnd
    (fun e he ↦ freeD_subset he)
  rw [card_freeD hg] at h
  exact h

/-! ## Section 3. The floor -/

theorem sum_map_const_mul {α : Type*} (c : ℝ) :
    ∀ l : List α, (l.map fun _ ↦ c).sum = (l.length : ℝ) * c
  | [] => by simp
  | _ :: l => by
      rw [List.map_cons, List.sum_cons, sum_map_const_mul c l, List.length_cons]
      push_cast
      ring

/-- A sum over a list of numbers each at least a function of the member is at least the sum of
the function. -/
theorem sum_map_ge {α : Type*} {F c : α → ℝ} :
    ∀ {l : List α}, (∀ a ∈ l, c a ≤ F a) → (l.map c).sum ≤ (l.map F).sum
  | [], _ => le_refl _
  | a :: l, h => by
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact add_le_add (h a (List.mem_cons.mpr (Or.inl rfl)))
        (sum_map_ge fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

/-- **The floor of the weighted second moments of the family.** For SU(2) at Wilson's weight on
the slice of side four with `0.32956 ≤ β ≤ 0.32957`: the sum over the 2800 walks of the family
of the level of the spin one half to the power of the length times the second moment is at
least `0.21185` times the total of the slice. -/
theorem floor_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    21185 / 100000 * qTot β ≤
      ∑ g ∈ fam.toFinset, spinLevel 1 β ^ g.length *
        ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) := by
  have ht : (1618759 / 10000000 : ℝ) ≤ spinLevel 1 β := level_one_window_ge hβ1
  have hq := qTot_nonneg β
  have hτ0 : (0 : ℝ) ≤ 1618759 / 10000000 := by norm_num
  -- the three kinds of members
  have hP : ∀ d ∈ descsP, (1618759 / 10000000) ^ 4 * (10301 / 10000 * qTot β) ≤
      spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) := by
    intro d hd
    rw [length_walkD_of_mem_descsP hd]
    exact mul_le_mul (pow_le_pow_left₀ hτ0 ht 4) (m2_square_ge hβ1 hβ2 hd)
      (mul_nonneg (by norm_num) hq) (pow_nonneg (hτ0.trans ht) 4)
  have hL : ∀ d ∈ descsL,
      (1618759 / 10000000) ^ 4 * ((1 - 3 * (2035 / 10000) ^ 4) * qTot β) ≤
      spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) := by
    intro d hd
    have hk : d.fr.length = 4 := (shape_of_mem_descsL hd).2
    have hm := m2_walk_ge hβ1 hβ2 (mem_descs_of_mem_descsL hd)
    rw [hk] at hm
    rw [length_walkD_of_mem_descsL hd]
    exact mul_le_mul (pow_le_pow_left₀ hτ0 ht 4) hm
      (mul_nonneg (by norm_num) hq) (pow_nonneg (hτ0.trans ht) 4)
  have hH : ∀ d ∈ descsH,
      (1618759 / 10000000) ^ 6 * ((1 - 3 * (2035 / 10000) ^ d.fr.length) * qTot β) ≤
      spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) := by
    intro d hd
    have hm := m2_walk_ge hβ1 hβ2 (mem_descs_of_mem_descsH hd)
    have h0 : (0 : ℝ) ≤ (1 - 3 * (2035 / 10000) ^ d.fr.length) * qTot β := by
      refine mul_nonneg ?_ hq
      rcases fr_length_of_mem_descsH hd with h | h | h <;> rw [h] <;> norm_num
    rw [length_walkD_of_mem_descsH hd]
    exact mul_le_mul (pow_le_pow_left₀ hτ0 ht 6) hm h0 (pow_nonneg (hτ0.trans ht) 6)
  -- the sum over the family as three sums over the lists
  have e1 : ∑ g ∈ fam.toFinset, spinLevel 1 β ^ g.length *
        ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) =
      (descsP.map fun d ↦ spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4)).sum +
      ((descsL.map fun d ↦ spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4)).sum +
      (descsH.map fun d ↦ spinLevel 1 β ^ (walkD d).length *
        ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4)).sum) := by
    rw [List.sum_toFinset _ fam_nodup, fam, List.map_map, descs, List.map_append,
      List.map_append, List.sum_append, List.sum_append]
    rfl
  have sP := sum_map_ge hP
  have sL := sum_map_ge hL
  have sH := sum_map_ge hH
  rw [sum_map_const_mul, length_descsP] at sP
  rw [sum_map_const_mul, length_descsL] at sL
  rw [sum_descsH_by_free fun k ↦
    (1618759 / 10000000 : ℝ) ^ 6 * ((1 - 3 * (2035 / 10000) ^ k) * qTot β)] at sH
  rw [e1]
  have key : (21185 / 100000 : ℝ) * qTot β ≤
      ((192 : ℕ) : ℝ) * ((1618759 / 10000000) ^ 4 * (10301 / 10000 * qTot β)) +
        (((48 : ℕ) : ℝ) *
            ((1618759 / 10000000) ^ 4 * ((1 - 3 * (2035 / 10000) ^ 4) * qTot β)) +
          (1152 * ((1618759 / 10000000 : ℝ) ^ 6 * ((1 - 3 * (2035 / 10000) ^ 2) * qTot β)) +
            256 * ((1618759 / 10000000 : ℝ) ^ 6 * ((1 - 3 * (2035 / 10000) ^ 3) * qTot β)) +
            1152 *
              ((1618759 / 10000000 : ℝ) ^ 6 * ((1 - 3 * (2035 / 10000) ^ 4) * qTot β)))) := by
    have e : ((192 : ℕ) : ℝ) * ((1618759 / 10000000) ^ 4 * (10301 / 10000 * qTot β)) +
        (((48 : ℕ) : ℝ) *
            ((1618759 / 10000000) ^ 4 * ((1 - 3 * (2035 / 10000) ^ 4) * qTot β)) +
          (1152 * ((1618759 / 10000000 : ℝ) ^ 6 * ((1 - 3 * (2035 / 10000) ^ 2) * qTot β)) +
            256 * ((1618759 / 10000000 : ℝ) ^ 6 * ((1 - 3 * (2035 / 10000) ^ 3) * qTot β)) +
            1152 *
              ((1618759 / 10000000 : ℝ) ^ 6 * ((1 - 3 * (2035 / 10000) ^ 4) * qTot β)))) =
        (((192 : ℕ) : ℝ) * ((1618759 / 10000000) ^ 4 * (10301 / 10000)) +
          (((48 : ℕ) : ℝ) * ((1618759 / 10000000) ^ 4 * (1 - 3 * (2035 / 10000) ^ 4)) +
            (1152 * ((1618759 / 10000000 : ℝ) ^ 6 * (1 - 3 * (2035 / 10000) ^ 2)) +
              256 * ((1618759 / 10000000 : ℝ) ^ 6 * (1 - 3 * (2035 / 10000) ^ 3)) +
              1152 * ((1618759 / 10000000 : ℝ) ^ 6 * (1 - 3 * (2035 / 10000) ^ 4))))) *
          qTot β := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) hq
  linarith

end

end Aperanton.FloorOfTheFamilyFourSix4D
