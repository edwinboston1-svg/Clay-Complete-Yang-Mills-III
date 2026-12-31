/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D

/-!
# Forged Negative Control for `GlobalConjugationSchurAdjointSofteningAndBandS24D`

Instantiates `twoHundredFiftySix_mul_softAlpha_softTailSharpness_le` at `b = 2`
(`256 * softAlpha (softTailSharpness 2) 2 ≤ 1 / 2`) first, then claims the strictly false reverse
inequality `1 / 2 < 256 * softAlpha (softTailSharpness 2) 2`. Rejected with a `Type mismatch` at
the claim (`LEAN_RC=1`).
-/

set_option autoImplicit false

open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
open Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D

namespace Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS2Forged1

theorem forged_softTailSharpness_exceeds_half :
    (1 / 2 : ℝ) < 256 * softAlpha (softTailSharpness 2) 2 := by
  have htrue : 256 * softAlpha (softTailSharpness 2) 2 ≤ 1 / 2 :=
    (twoHundredFiftySix_mul_softAlpha_softTailSharpness_le (by norm_num : (0 : ℝ) ≤ 2)).2.2
  exact htrue

end Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS2Forged1
