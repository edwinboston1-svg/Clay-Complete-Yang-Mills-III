import Aperanton.ColdBaseSchedule4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ColdBaseSchedule4D

-- Forged 3 (written 2026-12-01): a HYPOTHESIS on `swapDefect4D` is bent and handed to the
-- module's own row. CS2 asks a base under the bar `1 / 80`; here the base is only under
-- `1 / 79`. The unbent copy is `k_c_module` of the landing's probe (the same statement and the
-- same call with `1 / 80`).
theorem forged_g_c3 {β : ℝ} {nb : ℕ} (hnb : 0 < nb)
    (h : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β nb ≤ 1 / 79) :
    68 * swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 ^ 3 * nb) ≤
      (17 / 20 : ℝ) ^ (2 ^ 3) :=
  (dyad_rate_of_cold_base su2GaugeCarrier hnb h 3).1
