/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

/-!
# Forged Control 1 for `ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D`

Weakens `swapDefect4D G (charPlaq G R) β N ≤ 1 / 900` to `≤ 1 / 800` in
`doubledTime_swapDefect4D_le_of_bar_nine_hundred`.
Real countermodel: at `A = 1 / 800`, `q0_4d (1 / 800) > 1 / 100`, so squaring the half-time excited
trace no longer guarantees `≤ 1 / 40000` or `swapDefect4D β (2 * N) ≤ 1 / 20000` (and `aW 3 >
1 / 900` by `EFHR4` `margin_and_carrier_foils`).
Expected: `LEAN_RC=1`, single application type mismatch at `hA_bad` with zero `?m.` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

theorem forged1_bent_bar_eight_hundred
    (G : Type*) [inst1 : Group G] [inst2 : TopologicalSpace G] [inst3 : IsTopologicalGroup G]
    [inst4 : CompactSpace G] [inst5 : T2Space G] [inst6 : SecondCountableTopology G]
    [inst7 : MeasurableSpace G] [inst8 : BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [instN : NeZero N]
    (hA_bad : swapDefect4D G (charPlaq G R) β N ≤ 1 / 800) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 20000 :=
  (@doubledTime_swapDefect4D_le_of_bar_nine_hundred
    G inst1 inst2 inst3 inst4 inst5 inst6 inst7 inst8 d R β hβ N instN hA_bad).2.2.2.2.2

end Aperanton.Probes.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
