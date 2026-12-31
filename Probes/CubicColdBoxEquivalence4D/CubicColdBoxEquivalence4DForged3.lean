/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubicColdBoxEquivalence4D

/-!
# Negative Forgery 3 for `Aperanton.CubicColdBoxEquivalence4D`

Refuses claiming `4 * N` (two doublings, refuted in Reading Log 36.2) in place of `8 * N` (three).
-/

set_option autoImplicit false

namespace Aperanton.CubicColdBoxEquivalence4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D

theorem forged3_two_doublings_instead_of_three
    {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hbar : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80) :
    cubicDefect SU2Group su2FundRep β (4 * N) ≤ 1 / 80 :=
  (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar SU2Group su2FundRep hβ hN hbar).2

end Aperanton.CubicColdBoxEquivalence4DForged3
