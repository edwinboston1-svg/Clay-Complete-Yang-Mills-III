/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubicColdBoxEquivalence4D

/-!
# Negative Forgery 4 for `Aperanton.CubicColdBoxEquivalence4D`

Refuses claiming `104 * A ^ 2` (refuted in Reading Log 36.2) from `cubicDefect_two_mul_le_140_sq`.
-/

set_option autoImplicit false

namespace Aperanton.CubicColdBoxEquivalence4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D

theorem forged4_false_constant_104
    {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (hM : 0 < M)
    (hcub : cubicDefect SU2Group su2FundRep β M ≤ 1 / 80) :
    cubicDefect SU2Group su2FundRep β (2 * M) ≤
      104 * (cubicDefect SU2Group su2FundRep β M) ^ 2 :=
  cubicDefect_two_mul_le_140_sq SU2Group su2FundRep hβ hM hcub

end Aperanton.CubicColdBoxEquivalence4DForged4
