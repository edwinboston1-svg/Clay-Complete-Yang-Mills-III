/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ValuesOfTheTwoStrandsOfTheSpinOneOnTheSliceOfSideFourInTheRationalNumbers4D

/-!
# The sum over the two links of the values of the two strands of the spin one, evaluated by the
kernel

Namespace `Aperanton.SumOverTheTwoLinksEvaluatedByTheKernel4D`.

The closing terms of the first strand of the spin one at a link `g` of the slice of side four
are bounded, for each link `i` at the far end of `g` and each link `j` at its base, by the mean
of the sea times the three rational numbers `evA`, `evBC`, `evBX` of the moves of the three
links. Here the three numbers are put together with ceilings of the coefficients `c₁` and
`2 c₂` of the derivative of the weight cut at the spin one, and the kernel of Lean evaluates
the sum over the moves.

* `c1hiQ = 0.323764`, `c1x2Q = 0.647528`, `c22hiQ = 0.105764`: ceilings of `c₁`, `2 c₁` and
  `2 c₂` at the window; `tauQ = 5753 / 100000`.
* `FB mg mi mj = c1hiQ · max 0 (evBC mg mi mj) + c22hiQ · max 0 (evBX mg mi mj)`.
* `FI mg mi = c1x2Q · max 0 (evA mg mi) + c22hiQ · ∑ mj ≠ mg, FB mg mi mj`.
* `FB_nonneg`, `FI_nonneg`, `FB_cast`, `FI_cast`.
* `total_le`: THE STATEMENT. For each of the three axes `ag` of `g`, the sum of
  `FI (ag, false) mi` over the five moves `mi` other than the move back along `g` is at most
  `tauQ`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the script `proofplan_1219/jc/ev.cjs` (the
same recursion in exact rational arithmetic) reads `0.057528139` for each of the three axes,
against `tauQ = 0.05753`: for each move `mi`, `evA = 0.00736328`, and
`(evBC, evBX) = (0.0227871, 0.0346240)` for four of the five moves `mj`,
`(0.0289203, 0.0962821)` for the fifth.

THE CONTROLS: the positive parts `max 0` are taken so that the sums over the links at a site
are sums over moves of numbers that are not negative; the three values are positive in every
case that occurs, so the positive parts change no number.

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

namespace Aperanton.SumOverTheTwoLinksEvaluatedByTheKernel4D

open Aperanton.ClosedWalksOnTheTorus4D (Move opp)
open Aperanton.ValuesOfTheTwoStrandsOnTheSliceOfSideFour4D

/-- A ceiling of twice the level of the spin one half at the window. -/
def c1hiQ : ℚ := 323764 / 1000000

/-- A ceiling of four times the level of the spin one half at the window. -/
def c1x2Q : ℚ := 647528 / 1000000

/-- A ceiling of twice the coefficient of the spin one at the window. -/
def c22hiQ : ℚ := 105764 / 1000000

/-- The ceiling of the sum over the moves. -/
def tauQ : ℚ := 5753 / 100000

/-- The number of the families with `X` at `i`, for the moves of `g`, `i` and `j`. -/
def FB (mg mi mj : Move) : ℚ :=
  c1hiQ * max 0 (evBC mg mi mj) + c22hiQ * max 0 (evBX mg mi mj)

/-- The number of the first strand that left along `i`, for the moves of `g` and `i`. -/
def FI (mg mi : Move) : ℚ :=
  c1x2Q * max 0 (evA mg mi) + c22hiQ * ∑ mj ∈ Finset.univ.erase mg, FB mg mi mj

theorem FB_nonneg (mg mi mj : Move) : 0 ≤ FB mg mi mj := by
  unfold FB
  exact add_nonneg (mul_nonneg (by unfold c1hiQ; norm_num) (le_max_left 0 _))
    (mul_nonneg (by unfold c22hiQ; norm_num) (le_max_left 0 _))

theorem FI_nonneg (mg mi : Move) : 0 ≤ FI mg mi := by
  unfold FI
  exact add_nonneg (mul_nonneg (by unfold c1x2Q; norm_num) (le_max_left 0 _))
    (mul_nonneg (by unfold c22hiQ; norm_num)
      (Finset.sum_nonneg fun mj _ ↦ FB_nonneg mg mi mj))

theorem FB_cast (mg mi mj : Move) :
    ((FB mg mi mj : ℚ) : ℝ) =
      ((c1hiQ : ℚ) : ℝ) * ((max 0 (evBC mg mi mj) : ℚ) : ℝ) +
        ((c22hiQ : ℚ) : ℝ) * ((max 0 (evBX mg mi mj) : ℚ) : ℝ) := by
  unfold FB
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul]

theorem FI_cast (mg mi : Move) :
    ((FI mg mi : ℚ) : ℝ) =
      ((c1x2Q : ℚ) : ℝ) * ((max 0 (evA mg mi) : ℚ) : ℝ) +
        ((c22hiQ : ℚ) : ℝ) * ∑ mj ∈ Finset.univ.erase mg, ((FB mg mi mj : ℚ) : ℝ) := by
  unfold FI
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_sum]

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the values of the two strands at the moves of the three links
/-- **THE STATEMENT. The sum over the moves.** -/
theorem total_le : ∀ ag : Fin 3,
    ∑ mi ∈ Finset.univ.erase (opp ((ag, false) : Move)), FI (ag, false) mi ≤ tauQ := by
  decide +kernel

end Aperanton.SumOverTheTwoLinksEvaluatedByTheKernel4D
