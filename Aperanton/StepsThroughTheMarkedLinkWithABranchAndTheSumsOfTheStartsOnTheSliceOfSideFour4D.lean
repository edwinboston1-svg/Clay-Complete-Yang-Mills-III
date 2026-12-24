/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PotentialsOfTheTablesOnTheLinksOfTheSliceOfSideFourAndTheSystemOfTheWalks4D
import Aperanton.PotentialsOfTheWalksForTheSpinsUpToThreeAtTheMarkedLinkCheckedByTheKernel4D

/-!
# Steps through the marked link with a branch, and the sums of the starts, on the slice of side
four

Namespace `Aperanton.StepsThroughTheMarkedLinkWithABranch4D`.

The module of the potentials for the spins up to three holds, on natural numbers, the
inequality at the marked link `g` with two tables on each side (`G2OK`) and the numbers of the
starts (`StartOK`). Here they are read on the links of the slice of side four, with real
coefficients, in the form that the bound of the sum over the walks with the branch asks.

* `sum_two_le`: a sum of a combination of two functions with coefficients that are not
  negative.
* `g2_real`: the inequality at the marked link over the real numbers.
* `g2_system`: THE SYSTEM OF THE STEPS THROUGH THE MARKED LINK WITH A BRANCH. For tables with
  `G2OK` at the target `a`, at the two sites `c` of `g`:
  `[oth c g = a] 4 R_n + (1 / 2) Σ_{k ≠ g at oth c g} (ν₁ pot₁ + ν₂ pot₂) (oth c g) k
  + [c = a] 2 R_b + epsg Σ_{k at c} (β₁ pot₃ + β₂ pot₄) c k ≤ pot c g`, with `R_n = rn / rd`,
  `R_b = rb / rd`, `ν = n / cd`, `β = b / cd`, `epsg = egn / egd`.
* `mcode_far_ne`, `sum_far_le`: the links at the far site of `g` other than `g` have codes
  other than the code back along `g`, and a sum over them of a function of the code is at most
  the sum over the five other codes.
* `sum_targets_all_le`, `sum_targets_erase_le`: THE SUMS OF THE STARTS. Over the links `i` at
  the far site other than `g`, with the table of the target of the code of `i`: the sum over
  all the links at the base of `g` of the potential is at most `pairsAll / 10¹²`, and the sum
  over the links at the base other than `g` is at most `pairs / 10¹²`.
* `startOK_real`: the number of a start over the real numbers:
  `cF (b (i4 (SA / 10¹²))) + b (SP / 10¹²) ≤ K (Dn / 10⁹)`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no number is chosen here: the statements carry
the numbers of the tables. On the slice of side four the links at a site are its six moves, so
the sums over the links are the sums over the codes.

THE CONTROLS: the sum of the branch at `g` runs over all the links at the site, `g` among them,
as in the sum over the walks with the branch; the sum of the state that goes on runs over the
links other than `g` at the other site.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359): the densities of the spins from
three halves to three at a link of the full sea and of the sea cut at the spin one.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

namespace Aperanton.StepsThroughTheMarkedLinkWithABranch4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step Move moveOf opp code mv oppN code_injective)
open Aperanton.ValuesOfTheTwoStrandsOnTheSliceOfSideFour4D (mgOf)
open Aperanton.FirstRungFromTheSpinsAboveOne4D (sum_links_le_sum_moves moveOf_stepB_inj
  mem_atS_far_self mem_atS_base_self moveOf_far_self moveOf_base_self)
open Aperanton.PotentialsWithTheBranchOnTheSideFour4D
open Aperanton.PotentialsForTheSpinsUpToThree4D
open Aperanton.PotentialsOfTheTablesOnTheLinks4D

noncomputable section

local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The inequality at the marked link over the real numbers -/

/-- A sum of a combination of two functions with coefficients that are not negative. -/
theorem sum_two_le {ι : Type*} (S : Finset ι) (f h : ι → ℝ) {x y F H : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hf : ∑ k ∈ S, f k ≤ F) (hh : ∑ k ∈ S, h k ≤ H) :
    ∑ k ∈ S, (x * f k + y * h k) ≤ x * F + y * H := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hf hx) (mul_le_mul_of_nonneg_left hh hy)

/-- A quotient by the unit of the tables grows with its numerator. -/
theorem div_unit_le {x y : ℝ} (h : x ≤ y) : x / 10 ^ 12 ≤ y / 10 ^ 12 := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The inequality at the marked link over the real numbers, with the two closing terms as
given multiples. -/
theorem g2_real_core {n1 n2 b1 b2 rd cd egn egd S1 S2 Q1 Q2 T C1 C2 : ℕ} {r1 r2 : ℝ}
    (hrd : 0 < rd) (hcd : 0 < cd) (hegd : 0 < egd)
    (h1 : (C1 : ℝ) = r1 * (2 * cd * rd * egd * 10 ^ 12))
    (h2 : (C2 : ℝ) = r2 * (2 * cd * rd * egd * 10 ^ 12))
    (h : C1 + rd * egd * (n1 * S1 + n2 * S2) + C2 + 2 * egn * rd * (b1 * Q1 + b2 * Q2) ≤
      T * (2 * cd * rd * egd)) :
    r1 + 1 / 2 * ((n1 : ℝ) / cd * ((S1 : ℝ) / 10 ^ 12) + (n2 : ℝ) / cd * ((S2 : ℝ) / 10 ^ 12)) +
        r2 +
        (egn : ℝ) / egd *
          ((b1 : ℝ) / cd * ((Q1 : ℝ) / 10 ^ 12) + (b2 : ℝ) / cd * ((Q2 : ℝ) / 10 ^ 12)) ≤
      (T : ℝ) / 10 ^ 12 := by
  have hrd' : (0 : ℝ) < rd := Nat.cast_pos.mpr hrd
  have hcd' : (0 : ℝ) < cd := Nat.cast_pos.mpr hcd
  have heg' : (0 : ℝ) < egd := Nat.cast_pos.mpr hegd
  have hc : (C1 : ℝ) + rd * egd * (n1 * S1 + n2 * S2) + C2 +
      2 * egn * rd * (b1 * Q1 + b2 * Q2) ≤ T * (2 * cd * rd * egd) := by
    exact_mod_cast h
  rw [h1, h2] at hc
  have hD : (0 : ℝ) < 2 * cd * rd * egd * 10 ^ 12 :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hcd') hrd') heg') (by norm_num)
  have e : (r1 +
        1 / 2 * ((n1 : ℝ) / cd * ((S1 : ℝ) / 10 ^ 12) + (n2 : ℝ) / cd * ((S2 : ℝ) / 10 ^ 12)) +
        r2 +
        (egn : ℝ) / egd *
          ((b1 : ℝ) / cd * ((Q1 : ℝ) / 10 ^ 12) + (b2 : ℝ) / cd * ((Q2 : ℝ) / 10 ^ 12))) *
        (2 * cd * rd * egd * 10 ^ 12) =
      r1 * (2 * cd * rd * egd * 10 ^ 12) +
        (((n1 : ℝ) / cd * cd) * ((S1 : ℝ) / 10 ^ 12 * 10 ^ 12) +
          ((n2 : ℝ) / cd * cd) * ((S2 : ℝ) / 10 ^ 12 * 10 ^ 12)) * (rd * egd) +
        r2 * (2 * cd * rd * egd * 10 ^ 12) +
        ((egn : ℝ) / egd * egd) *
          (((b1 : ℝ) / cd * cd) * ((Q1 : ℝ) / 10 ^ 12 * 10 ^ 12) +
            ((b2 : ℝ) / cd * cd) * ((Q2 : ℝ) / 10 ^ 12 * 10 ^ 12)) * (2 * rd) := by
    ring
  have e' : (T : ℝ) / 10 ^ 12 * (2 * cd * rd * egd * 10 ^ 12) =
      ((T : ℝ) / 10 ^ 12 * 10 ^ 12) * (2 * cd * rd * egd) := by
    ring
  refine le_of_mul_le_mul_right ?_ hD
  rw [e, e', cast_div_mul n1 hcd, cast_div_mul n2 hcd, cast_div_mul b1 hcd, cast_div_mul b2 hcd,
    cast_div_mul egn hegd, div_unit_mul, div_unit_mul, div_unit_mul, div_unit_mul, div_unit_mul]
  linarith

/-- **The inequality at the marked link with two tables on each side, over the real
numbers.** -/
theorem g2_real {n1 n2 b1 b2 rn rb rd cd egn egd S1 S2 Q1 Q2 T : ℕ} {p q : Prop} [Decidable p]
    [Decidable q] (hrd : 0 < rd) (hcd : 0 < cd) (hegd : 0 < egd)
    (h : (if p then 8 * rn * (cd * egd * U) else 0) + rd * egd * (n1 * S1 + n2 * S2) +
        (if q then 4 * rb * (cd * egd * U) else 0) + 2 * egn * rd * (b1 * Q1 + b2 * Q2) ≤
      T * (2 * cd * rd * egd)) :
    (if p then 4 * ((rn : ℝ) / rd) else 0) +
        1 / 2 * ((n1 : ℝ) / cd * ((S1 : ℝ) / 10 ^ 12) + (n2 : ℝ) / cd * ((S2 : ℝ) / 10 ^ 12)) +
        (if q then 2 * ((rb : ℝ) / rd) else 0) +
        (egn : ℝ) / egd *
          ((b1 : ℝ) / cd * ((Q1 : ℝ) / 10 ^ 12) + (b2 : ℝ) / cd * ((Q2 : ℝ) / 10 ^ 12)) ≤
      (T : ℝ) / 10 ^ 12 := by
  have hL1 : ((8 * rn * (cd * egd * U) : ℕ) : ℝ) = 8 * (rn : ℝ) * (cd * egd * 10 ^ 12) := by
    unfold U
    push_cast
    ring
  have hL2 : ((4 * rb * (cd * egd * U) : ℕ) : ℝ) = 4 * (rb : ℝ) * (cd * egd * 10 ^ 12) := by
    unfold U
    push_cast
    ring
  have e1 : 4 * ((rn : ℝ) / rd) * (2 * cd * rd * egd * 10 ^ 12) =
      8 * ((rn : ℝ) / rd * rd) * (cd * egd * 10 ^ 12) := by
    ring
  have e2 : 2 * ((rb : ℝ) / rd) * (2 * cd * rd * egd * 10 ^ 12) =
      4 * ((rb : ℝ) / rd * rd) * (cd * egd * 10 ^ 12) := by
    ring
  have c1 : ((8 * rn * (cd * egd * U) : ℕ) : ℝ) =
      4 * ((rn : ℝ) / rd) * (2 * cd * rd * egd * 10 ^ 12) := by
    rw [hL1, e1, cast_div_mul rn hrd]
  have c2 : ((4 * rb * (cd * egd * U) : ℕ) : ℝ) =
      2 * ((rb : ℝ) / rd) * (2 * cd * rd * egd * 10 ^ 12) := by
    rw [hL2, e2, cast_div_mul rb hrd]
  exact g2_real_core hrd hcd hegd (ite_cast_eq c1) (ite_cast_eq c2) h

/-! ## Section 2. The system on the links of the slice -/

set_option maxRecDepth 8000 in
/-- The system of a step through the marked link with a branch, at a site with given
coordinates and code. -/
theorem g2_system_at (g : Link3D M4) (a : Site3D M4) {n1 n2 b1 b2 rn rb rd cd egn egd : ℕ}
    (hrd : 0 < rd) (hcd : 0 < cd) (hegd : 0 < egd) (T1 T2 B1 B2 T : Tab) {c : Site3D M4}
    (hc : g ∈ atS Finset.univ c) {x0 x1 x2 j : ℕ} (hx0 : relc g c 0 = x0)
    (hx1 : relc g c 1 = x1) (hx2 : relc g c 2 = x2) (hj : mcode c g = j)
    (hnat : g2L g.2.val n1 n2 T1 T2 b1 b2 B1 B2 rn rb rd cd egn egd (relc g a 0) (relc g a 1)
        (relc g a 2) x0 x1 x2 j ≤ tvA g.2.val T x0 x1 x2 j * (2 * cd * rd * egd)) :
    (if oth c g = a then 4 * ((rn : ℝ) / rd) else 0) +
        1 / 2 * ∑ k ∈ (atS Finset.univ (oth c g)).erase g,
          ((n1 : ℝ) / cd * pot g T1 (oth c g) k + (n2 : ℝ) / cd * pot g T2 (oth c g) k) +
        (if c = a then 2 * ((rb : ℝ) / rd) else 0) +
        (egn : ℝ) / egd * ∑ k ∈ atS Finset.univ c,
          ((b1 : ℝ) / cd * pot g B1 c k + (b2 : ℝ) / cd * pot g B2 c k) ≤
      pot g T c g := by
  subst hx0 hx1 hx2 hj
  unfold g2L at hnat
  have hreal := g2_real hrd hcd hegd hnat
  have hc1 : oth c g = a ↔
      (mv 0 (mcode c g) (relc g c 0) = relc g a 0 ∧
        mv 1 (mcode c g) (relc g c 1) = relc g a 1 ∧
        mv 2 (mcode c g) (relc g c 2) = relc g a 2) := by
    have h := site_eq_iff_relc g (oth c g) a
    rw [relc_oth g hc 0, relc_oth g hc 1, relc_oth g hc 2] at h
    exact h
  have hc2 := site_eq_iff_relc g c a
  have hν1 : (0 : ℝ) ≤ (n1 : ℝ) / cd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hν2 : (0 : ℝ) ≤ (n2 : ℝ) / cd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hβ1 : (0 : ℝ) ≤ (b1 : ℝ) / cd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hβ2 : (0 : ℝ) ≤ (b2 : ℝ) / cd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hε : (0 : ℝ) ≤ (egn : ℝ) / egd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hA := sum_two_le ((atS Finset.univ (oth c g)).erase g) (fun k ↦ pot g T1 (oth c g) k)
    (fun k ↦ pot g T2 (oth c g) k) hν1 hν2 (sum_pot_next_le g T1 hc) (sum_pot_next_le g T2 hc)
  have hB := sum_two_le (atS Finset.univ c) (fun k ↦ pot g B1 c k) (fun k ↦ pot g B2 c k)
    hβ1 hβ2 (sum_pot_all_le g B1 c) (sum_pot_all_le g B2 c)
  have h3 := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h4 := mul_le_mul_of_nonneg_left hB hε
  rw [ite_iff hc1, ite_iff hc2]
  exact le_trans (add_le_add (add_le_add (add_le_add le_rfl h3) le_rfl) h4) hreal

set_option maxRecDepth 8000 in
/-- **THE SYSTEM OF THE STEPS THROUGH THE MARKED LINK WITH A BRANCH**, for the potentials of
tables that satisfy the inequalities of the kernel with the target `a`. -/
theorem g2_system (g : Link3D M4) (a : Site3D M4) {n1 n2 b1 b2 rn rb rd cd egn egd : ℕ}
    (hrd : 0 < rd) (hcd : 0 < cd) (hegd : 0 < egd) (T1 T2 B1 B2 T : Tab)
    (hT : G2OK g.2.val n1 n2 T1 T2 b1 b2 B1 B2 rn rb rd cd egn egd T (relc g a 0) (relc g a 1)
      (relc g a 2))
    {c : Site3D M4} (hc : g ∈ atS Finset.univ c) :
    (if oth c g = a then 4 * ((rn : ℝ) / rd) else 0) +
        1 / 2 * ∑ k ∈ (atS Finset.univ (oth c g)).erase g,
          ((n1 : ℝ) / cd * pot g T1 (oth c g) k + (n2 : ℝ) / cd * pot g T2 (oth c g) k) +
        (if c = a then 2 * ((rb : ℝ) / rd) else 0) +
        (egn : ℝ) / egd * ∑ k ∈ atS Finset.univ c,
          ((b1 : ℝ) / cd * pot g B1 c k + (b2 : ℝ) / cd * pot g B2 c k) ≤
      pot g T c g := by
  have hends : g.1 = c ∨ far g = c := by
    unfold atS at hc
    exact (Finset.mem_filter.mp hc).2
  rcases hends with h | h
  · subst h
    have hj : mcode g.1 g = 2 * g.2.val := by
      unfold mcode
      rw [moveOf_base_self]
      exact code_fwd g.2
    exact g2_system_at g a hrd hcd hegd T1 T2 B1 B2 T hc (relc_base g 0) (relc_base g 1)
      (relc_base g 2) hj hT.1
  · subst h
    have hj : mcode (far g) g = 2 * g.2.val + 1 := by
      unfold mcode
      rw [moveOf_far_self]
      exact code_bwd g.2
    exact g2_system_at g a hrd hcd hegd T1 T2 B1 B2 T hc (relc_far g 0) (relc_far g 1)
      (relc_far g 2) hj hT.2

/-! ## Section 3. The sums of the starts -/

set_option maxRecDepth 8000 in
/-- A link at the far site of the marked link, other than it, does not have the code of the
move back along the marked link. -/
theorem mcode_far_ne (g : Link3D M4) {i : Link3D M4}
    (hi : i ∈ (atS Finset.univ (far g)).erase g) : mcode (far g) i ≠ 2 * g.2.val + 1 := by
  intro h
  have hg : mcode (far g) g = 2 * g.2.val + 1 := by
    unfold mcode
    rw [moveOf_far_self]
    exact code_bwd g.2
  have hm : moveOf ((i, stB (far g) i) : Step M4) = moveOf ((g, stB (far g) g) : Step M4) :=
    code_injective (h.trans hg.symm)
  exact Finset.ne_of_mem_erase hi
    (moveOf_stepB_inj (Finset.mem_of_mem_erase hi) (mem_atS_far_self g) hm)

set_option maxRecDepth 8000 in
/-- **A sum over the links at the far site of the marked link other than it**, of a function of
the code of the link, is at most the sum of the function over the codes other than the code
back. -/
theorem sum_far_le (g : Link3D M4) (G : ℕ → ℕ) :
    ∑ i ∈ (atS Finset.univ (far g)).erase g, ((G (mcode (far g) i) : ℕ) : ℝ) ≤
      ((sumOther G (2 * g.2.val + 1) : ℕ) : ℝ) := by
  have h := sum_links_le_sum_moves (far g) (mem_atS_far_self g)
    (fun m ↦ ((G (code m) : ℕ) : ℝ)) (fun m ↦ Nat.cast_nonneg _)
  have e1 : ∑ m ∈ Finset.univ.erase (moveOf ((g, stB (far g) g) : Step M4)),
        ((G (code m) : ℕ) : ℝ) = ((sumOther G (2 * g.2.val + 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_erase_code G (moveOf ((g, stB (far g) g) : Step M4)),
      moveOf_far_self]
    exact congrArg (fun n : ℕ ↦ ((sumOther G n : ℕ) : ℝ)) (code_bwd g.2)
  exact le_of_le_of_eq h e1

set_option maxRecDepth 8000 in
/-- **THE SUM OF THE STARTS OVER ALL THE LINKS AT THE BASE.** Over the links `i` at the far site
of the marked link other than it, with the table of the target of the code of `i`, the sum over
all the links at the base of the potential is at most the number `pairsAll` of the tables. -/
theorem sum_targets_all_le (g : Link3D M4) (P : ℕ → Tab) :
    ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ atS Finset.univ g.1, pot g (P (rotc g.2.val (mcode (far g) i))) g.1 j ≤
      ((pairsAll g.2.val P : ℕ) : ℝ) / 10 ^ 12 := by
  have h1 : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      ∑ j ∈ atS Finset.univ g.1, pot g (P (rotc g.2.val (mcode (far g) i))) g.1 j ≤
        (((fun t ↦ sumAll (fun j ↦ tvA g.2.val (P (rotc g.2.val t)) 0 0 0 j))
          (mcode (far g) i) : ℕ) : ℝ) / 10 ^ 12 := by
    intro i _
    have h := sum_pot_all_le g (P (rotc g.2.val (mcode (far g) i))) g.1
    rw [relc_base g 0, relc_base g 1, relc_base g 2] at h
    exact h
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.sum_div] at h2
  exact le_trans h2 (div_unit_le
    (sum_far_le g (fun t ↦ sumAll (fun j ↦ tvA g.2.val (P (rotc g.2.val t)) 0 0 0 j))))

set_option maxRecDepth 8000 in
/-- **THE SUM OF THE STARTS OVER THE LINKS AT THE BASE OTHER THAN THE MARKED LINK**: at most the
number `pairs` of the tables. -/
theorem sum_targets_erase_le (g : Link3D M4) (P : ℕ → Tab) :
    ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          pot g (P (rotc g.2.val (mcode (far g) i))) g.1 j ≤
      ((pairs g.2.val P : ℕ) : ℝ) / 10 ^ 12 := by
  have hj : mcode g.1 g = 2 * g.2.val := by
    unfold mcode
    rw [moveOf_base_self]
    exact code_fwd g.2
  have h1 : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      ∑ j ∈ (atS Finset.univ g.1).erase g,
          pot g (P (rotc g.2.val (mcode (far g) i))) g.1 j ≤
        (((fun t ↦ sumOther (fun j ↦ tvA g.2.val (P (rotc g.2.val t)) 0 0 0 j) (2 * g.2.val))
          (mcode (far g) i) : ℕ) : ℝ) / 10 ^ 12 := by
    intro i _
    have h := sum_pot_erase_le g (P (rotc g.2.val (mcode (far g) i))) (mem_atS_base_self g)
    rw [relc_base g 0, relc_base g 1, relc_base g 2, hj] at h
    exact h
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.sum_div] at h2
  exact le_trans h2 (div_unit_le (sum_far_le g
    (fun t ↦ sumOther (fun j ↦ tvA g.2.val (P (rotc g.2.val t)) 0 0 0 j) (2 * g.2.val))))

/-- **The number of the start of a spin over the real numbers.** -/
theorem startOK_real {bn bd i4n i4d cFn cFd K SA SP Dn : ℕ} (hbd : 0 < bd) (hi4d : 0 < i4d)
    (hcFd : 0 < cFd)
    (h : cFn * bn * i4n * SA * 10 ^ 9 + bn * SP * (cFd * i4d) * 10 ^ 9 ≤
      K * Dn * (cFd * bd * i4d * U)) :
    (cFn : ℝ) / cFd * ((bn : ℝ) / bd * ((i4n : ℝ) / i4d * ((SA : ℝ) / 10 ^ 12))) +
        (bn : ℝ) / bd * ((SP : ℝ) / 10 ^ 12) ≤ (K : ℝ) * ((Dn : ℝ) / 10 ^ 9) := by
  have hbd' : (0 : ℝ) < bd := Nat.cast_pos.mpr hbd
  have hi4d' : (0 : ℝ) < i4d := Nat.cast_pos.mpr hi4d
  have hcFd' : (0 : ℝ) < cFd := Nat.cast_pos.mpr hcFd
  have hc : (cFn : ℝ) * bn * i4n * SA * 10 ^ 9 + bn * SP * (cFd * i4d) * 10 ^ 9 ≤
      K * Dn * (cFd * bd * i4d * 10 ^ 12) := by
    unfold U at h
    exact_mod_cast h
  have hD : (0 : ℝ) < cFd * bd * i4d * 10 ^ 12 * 10 ^ 9 :=
    mul_pos (mul_pos (mul_pos (mul_pos hcFd' hbd') hi4d') (by norm_num)) (by norm_num)
  have e : ((cFn : ℝ) / cFd * ((bn : ℝ) / bd * ((i4n : ℝ) / i4d * ((SA : ℝ) / 10 ^ 12))) +
        (bn : ℝ) / bd * ((SP : ℝ) / 10 ^ 12)) * (cFd * bd * i4d * 10 ^ 12 * 10 ^ 9) =
      ((cFn : ℝ) / cFd * cFd) * ((bn : ℝ) / bd * bd) * ((i4n : ℝ) / i4d * i4d) *
          ((SA : ℝ) / 10 ^ 12 * 10 ^ 12) * 10 ^ 9 +
        ((bn : ℝ) / bd * bd) * ((SP : ℝ) / 10 ^ 12 * 10 ^ 12) * (cFd * i4d) * 10 ^ 9 := by
    ring
  have e' : (K : ℝ) * ((Dn : ℝ) / 10 ^ 9) * (cFd * bd * i4d * 10 ^ 12 * 10 ^ 9) =
      K * ((Dn : ℝ) / 10 ^ 9 * 10 ^ 9) * (cFd * bd * i4d * 10 ^ 12) := by
    ring
  have e9 : (Dn : ℝ) / 10 ^ 9 * 10 ^ 9 = Dn := div_mul_cancel₀ _ (by norm_num)
  refine le_of_mul_le_mul_right ?_ hD
  rw [e, e', cast_div_mul cFn hcFd, cast_div_mul bn hbd, cast_div_mul i4n hi4d, div_unit_mul,
    div_unit_mul, e9]
  linarith

end

end Aperanton.StepsThroughTheMarkedLinkWithABranch4D
