import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged5

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

-- Forged 5 (written 2026-12-02): the HYPOTHESIS on `swapDefect4D` is bent and handed to the
-- module's own rung `TRHC1c`. The rung asks the base box under `1 / 900`; here it is only under
-- the plain bar `1 / 80`. Every other hypothesis is as the rung asks it. The unbent copy is
-- `unbent_forged2` of the second positive text.
theorem forged_sameTime_rung_from_the_plain_bar
    (R : ContUnitaryRep SU2Group 2) {β β' η_same : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (N : ℕ) [NeZero N]
    (hA_bent : swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 80)
    (hη : η_same ≤ 7 / 100)
    (hcomp_same : ∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (slice4 N) R β' K N ≤
        normTrace SU2Group (slice4 N) R β K N + η_same) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β' (2 * N) ≤ 9 / 800 ∧
      swapDefect4D SU2Group (charPlaq SU2Group R) β' (2 * N) ≤ 1 / 80 :=
  @swapDefect4D_rung_of_sameTime_trace_slack SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β β' η_same hβ hβ' N inferInstance hA_bent hη hcomp_same

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged5
