/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# Forged Control 1 for `Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`

**Bent hypothesis:** Replaces `swapDefect4D ... β N ≤ 1 / 75` with `swapDefect4D ... β N ≤ 10` in
`sublevel_le_lastColdOf_double`.
**Countermodel:** On `SU2Group` at `N = 1`, `swapDefect4D` is uniformly bounded above by `3 * log 2
< 10` at all couplings `β`, so `β = lastColdOf SU2Group L 2 + 1` satisfies `≤ 10` while violating
`β ≤ lastColdOf SU2Group L 2`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

noncomputable section

theorem forged1_sublevel_trap_above_contracting_bar
    (G : Type) [instG : Group G] [instTop : TopologicalSpace G]
    [instTG : IsTopologicalGroup G] [instComp : CompactSpace G]
    [instT2 : T2Space G] [instSC : SecondCountableTopology G]
    [instMeas : MeasurableSpace G] [instBor : BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {β : ℝ}
    (h_bad : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 10) :
    β ≤ lastColdOf G L (2 * N) :=
  @sublevel_le_lastColdOf_double.{0} G instG instTop instTG instComp instT2 instSC instMeas
    instBor L N hN β h_bad

end

end Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DForged1
