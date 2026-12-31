/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UnimodalCoverAndWeakenedStepTransition4D

/-!
# Forged Control 1 for `Aperanton.UnimodalCoverAndWeakenedStepTransition4D`

Weakens `(hN5 : 5 ≤ N)` to `(hN_bad : 4 ≤ N)` in `sun_ge5_three_distinct_strict_localMax` (testing
the `N = 4` vs `N ≥ 5` Morse critical-point boundary of `(UM*)`). Must fail with `LEAN_RC=1` and a
single `Application type mismatch` error with zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D

open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D

theorem forged1_su4_passed_to_sun_ge5_localMax (N : ℕ) (hN_bad : 4 ≤ N) :
    let hN2 : 2 ≤ N := by omega
    let F_N := sunFaithfulGaugeCarrier N hN2
    let k₁ : Fin N := ⟨1, by omega⟩
    let k_neg : Fin N := ⟨N - 1, by omega⟩
    let ω_pos : SUNGroup N := sunScalarElem (sunRoot N k₁) (sunRoot_pow N k₁) (sunRoot_norm N k₁)
    let ω_neg : SUNGroup N :=
      sunScalarElem (sunRoot N k_neg) (sunRoot_pow N k_neg) (sunRoot_norm N k_neg)
    0 < Real.cos (2 * Real.pi / (N : ℝ)) ∧
    (1 : SUNGroup N) ≠ ω_pos ∧ (1 : SUNGroup N) ≠ ω_neg ∧ ω_pos ≠ ω_neg ∧
    IsLocalMax F_N.wilsonPlaq 1 ∧
    IsLocalMax F_N.wilsonPlaq ω_pos ∧
    IsLocalMax F_N.wilsonPlaq ω_neg ∧
    ¬ UnimodalOnCover (MonoidHom.id (SUNGroup N)) F_N.wilsonPlaq :=
  sun_ge5_three_distinct_strict_localMax N hN_bad

end Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D
