/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PuncturedRegionStoppingTripleBound4D

/-!
# Consumer Probe for `PuncturedRegionStoppingTripleBound4D`
-/

set_option autoImplicit false

namespace Aperanton.PuncturedRegionStoppingTripleBoundProbe

open Aperanton Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.PuncturedRegionStoppingTripleBound4D

noncomputable section

/-- Type-level consumer check on `singleStoppingTriple_restFactor_integral_le_orp2b` and
    `quartic_lt_one_add_inv_pow_orp2b` on `SU(2)`. -/
theorem probe_quartic_lt_one_add_inv_pow :
    ∃ M_layers : ℕ, 1 ≤ M_layers ∧
      (((2 * (8 + M_layers * 9) + 1) ^ 4 : ℕ) : ℝ) < (1 + 1 / (10 : ℝ)) ^ M_layers :=
  quartic_lt_one_add_inv_pow_orp2b 8 9 10 (by decide)

#check @triple_gluingCost_integral_le_orp2b
#check @stoppingTriple_rate_rem_le_orp2b
#print axioms probe_quartic_lt_one_add_inv_pow

end

end Aperanton.PuncturedRegionStoppingTripleBoundProbe
