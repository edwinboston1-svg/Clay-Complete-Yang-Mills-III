/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

/-!
# Forged Control 2 for `ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D`

Weakens the `249 / 20000` (`= 1 / 80 - 1 / 20000`) finite-time plaquette-shift budget to
`250 / 20000` (`= 1 / 80`) in `swapDefect4D_rung_of_finiteTime_plaquette_shift`.
Real countermodel: when `exactAxis0Defect β (2 * N) (slice4 N) = 1 / 20000` and the Feynman–Hellmann
shift integral equals `250 / 20000`, `1 / 20000 + 250 / 20000 = 251 / 20000 > 1 / 80` (`EFHR4`
`margin_and_carrier_foils`).
Expected: `LEAN_RC=1`, single application type mismatch at `hshift_bad`, zero `?m.` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

open Set
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

theorem forged2_bent_plaquette_shift_budget
    (G : Type*) [inst1 : Group G] [inst2 : TopologicalSpace G] [inst3 : IsTopologicalGroup G]
    [inst4 : CompactSpace G] [inst5 : T2Space G] [inst6 : SecondCountableTopology G]
    [inst7 : MeasurableSpace G] [inst8 : BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ_le : β ≤ β') (N : ℕ) [instN : NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hshift_bad : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      letI : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
      ∀ u ∈ Set.Icc β β',
        (β' - β) * (1536 * (N : ℝ) ^ 4) *
          (meanPlaq4D G (charPlaq G R) u (cons4 (2 * N) (slice4 N)) -
            meanPlaq4D G (charPlaq G R) u (cons4 (4 * N) (slice4 N))) ≤ 250 / 20000) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 :=
  @swapDefect4D_rung_of_finiteTime_plaquette_shift
    G inst1 inst2 inst3 inst4 inst5 inst6 inst7 inst8 d R β β' hβ hβ_le N instN hA hshift_bad

end Aperanton.Probes.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
