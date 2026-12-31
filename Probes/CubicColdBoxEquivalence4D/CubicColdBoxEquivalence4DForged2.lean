/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubicColdBoxEquivalence4D

/-!
# Negative Forgery 2 for `Aperanton.CubicColdBoxEquivalence4D`

Refuses negative coupling `-1 ≤ β` where `0 ≤ β` (transfer-matrix positivity) is required.
-/

set_option autoImplicit false

namespace Aperanton.CubicColdBoxEquivalence4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D

theorem forged2_negative_coupling
    {β : ℝ} (hβ_bad : -1 ≤ β) {M : ℕ} (hM : 0 < M)
    (hcub : cubicDefect SU2Group su2FundRep β M ≤ 1 / 80) :
    cubicDefect SU2Group su2FundRep β (2 * M) ≤
      140 * (cubicDefect SU2Group su2FundRep β M) ^ 2 :=
  cubicDefect_two_mul_le_140_sq SU2Group su2FundRep hβ_bad hM hcub

end Aperanton.CubicColdBoxEquivalence4DForged2
