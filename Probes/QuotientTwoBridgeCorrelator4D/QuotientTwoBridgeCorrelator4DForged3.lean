/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientTwoBridgeCorrelator4D

/-!
# Control `Forged3` for `Aperanton.QuotientTwoBridgeCorrelator4D`

Bends the nonzero-wavevector hypothesis `∑ ρ : Fin 4, (k ρ) ^ 2 ≠ 0` in
`hyperoctahedral_plaquette_curl_trace_sum_eq_three` to `hk_bad : 0 ≤ ∑ ρ : Fin 4, (k ρ) ^ 2`
(false at `k = 0`, where `0 / 0 = 0 ≠ 3`). Lean must refuse `hk_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientTwoBridgeCorrelator4DForged3

open Finset
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D)
open Aperanton.QuotientTwoBridgeCorrelator4D

theorem forged3_curl_trace_sum_at_zero_wavevector
    (k : Fin 4 → ℝ) (hk_bad : 0 ≤ ∑ ρ : Fin 4, (k ρ) ^ 2) :
    (∑ p : Plane4D, ((k p.1.1) ^ 2 + (k p.1.2) ^ 2) / ∑ ρ : Fin 4, (k ρ) ^ 2) = 3 :=
  hyperoctahedral_plaquette_curl_trace_sum_eq_three k hk_bad

end Aperanton.QuotientTwoBridgeCorrelator4DForged3
