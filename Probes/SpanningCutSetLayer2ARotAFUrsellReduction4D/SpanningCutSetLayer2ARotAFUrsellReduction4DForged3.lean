/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

/-!
# Control `Forged3` (Brillouin-Zone Cutoff Dropped in `RAUR1` Green-Symbol Bound) for
# `Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D`

Drops `∀ μ : Fin 4, |a * p μ| ≤ Real.pi` in
`lattice_fourier_symbol_o4_isotropy_and_brillouin_green_diff.2.2` to tautological
`∀ μ : Fin 4, |a * p μ| = |a * p μ|` (falsified at the Brillouin doubler
`p = ![2 * π / a, 0, 0, 0]`, where `sin(a * p_0 / 2) = sin π = 0`, so `latLapSymbol4D a p = 0 <
(4 / π²) * euclidNormSq4 p`). Lean must refuse `hunbdd` with `LEAN_RC=1` and `0 ?m.`.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DForged3

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

theorem forged3_brillouin_doubler_unbounded_in_green_diff
    (a : ℝ) (ha : 0 < a) (p : Spacetime4)
    (hunbdd : ∀ μ : Fin 4, |a * p μ| = |a * p μ|)
    (hp_pos : 0 < euclidNormSq4 p) :
    (4 / Real.pi ^ 2) * euclidNormSq4 p ≤ latLapSymbol4D a p :=
  (@lattice_fourier_symbol_o4_isotropy_and_brillouin_green_diff.2.2 a ha p hunbdd hp_pos).1

end Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DForged3
