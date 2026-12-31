/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubicColdBoxEquivalence4D

/-!
# Negative Forgery 1 for `Aperanton.CubicColdBoxEquivalence4D`

Refuses weakened lattice defect hypothesis `swapDefect4D ≤ 1` where `≤ 1 / 80` is required.
-/

set_option autoImplicit false

namespace Aperanton.CubicColdBoxEquivalence4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D

theorem forged1_weakened_cold_bar
    {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hbar_bad : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1) :
    cubicDefect SU2Group su2FundRep β (8 * N) ≤ 1 / 120 ∧
    cubicDefect SU2Group su2FundRep β (8 * N) ≤ 1 / 80 :=
  cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar SU2Group su2FundRep hβ hN hbar_bad

end Aperanton.CubicColdBoxEquivalence4DForged1
