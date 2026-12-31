import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged6

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

-- Forged 6 (written 2026-12-02): the open HYPOTHESIS `hcomp_same` of the walk `TRHC2c` is bent
-- and handed to the module's own row. The row asks the same-time comparison of `normTrace` with
-- the slack `7 / 100`; here the slack is `1`. The schedule diverges as the row asks. The unbent
-- copy is `unbent_forged3` of the second positive text.
theorem forged_walk_with_unit_trace_slack
    (C : CompactNonAbelianGaugeCarrier SU2Group 2) (βs : ℕ → ℝ)
    (h0 : βs 0 = 0) (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hcomp_bent : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D SU2Group C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        normTrace SU2Group (slice4 N) C.rep (βs (j + 1)) K N ≤
          normTrace SU2Group (slice4 N) C.rep (βs j) K N + 1) :
    UnboundedCold (swapDefect4D SU2Group C.wilsonPlaq) :=
  @unboundedCold_of_sameTime_trace_slack_walk SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 C βs h0 hβs htop hcomp_bent

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged6
