/-
  ColdBaseScheduleForged2.lean -- FORGERY G-C2 of section 37 of the slope page: CS2 with the
  coldness of the base left out.
  It must fail to elaborate by a type mismatch at the forged call.
-/
import Aperanton.ColdBaseSchedule4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.flexible false
set_option maxSynthPendingDepth 3

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ColdBaseSchedule4D

theorem forged_g_c2 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    {nb : ℕ} (hnb : 0 < nb) (r : ℕ) :
    68 * swapDefect4D G C.wilsonPlaq β (2 ^ r * nb) ≤ (17 / 20 : ℝ) ^ (2 ^ r) :=
  (dyad_rate_of_cold_base C hnb r).1
