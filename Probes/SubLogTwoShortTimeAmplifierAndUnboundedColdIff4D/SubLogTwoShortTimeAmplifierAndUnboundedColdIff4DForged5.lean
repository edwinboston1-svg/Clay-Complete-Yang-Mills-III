import Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

set_option autoImplicit false

namespace Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged5

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D
open Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

-- Forged 5 (written 2026-12-02): the HYPOTHESIS on Wilson's short-time defect is bent and handed
-- to the module's own row `SLTA1b`. The row asks `exactAxis0Defect ... ≤ Real.log (2 - δ)`; here
-- the bar is `Real.log (3 - δ)`, above `log 2`. Every other hypothesis is as the row asks it.
-- The unbent copy is `unbent_forged1` of the second positive text.
theorem forged_shortTime_bar_above_log_two
    (R : ContUnitaryRep SU2Group 2) {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N n : ℕ) [NeZero N] [NeZero n] (hnN : n ≤ N)
    (hratio : 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80)
    (hsub_bent : exactAxis0Defect SU2Group R β n (cubeSlice4D N) ≤ Real.log (3 - δ)) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 80 :=
  @swapDefect4D_cold_of_subLogTwo_shortTime SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β δ hβ hδ0 hδ1 N n inferInstance inferInstance hnN hratio hsub_bent

end Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged5
