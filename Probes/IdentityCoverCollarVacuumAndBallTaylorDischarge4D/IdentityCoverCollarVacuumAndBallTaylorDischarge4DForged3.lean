/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

/-!
# Forged Control 3 (`IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged3`)

Relaxes `euclidNorm4 z ≤ 1` to `0 ≤ euclidNorm4 z` in `rho_mul_inv_pow9_le_rpow_opeRem`. Must fail
to compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`); refuted by `k5c_forged3_countermodel`
in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged3

open Aperanton.ClayYangMillsDefs
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

theorem forged_rho_mul_inv_pow9_without_unit_ball
    (E_ope : OPERemainderExponent4D) (K_ord : ℕ) {z : Spacetime4} {ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_nn : 0 ≤ euclidNorm4 z)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9)) :
    ρ / (euclidNorm4 z) ^ 9 ≤ (euclidNorm4 z) ^ (E_ope.M K_ord) :=
  rho_mul_inv_pow9_le_rpow_opeRem E_ope K_ord (z := z) (ρ := ρ) hz_pos hz_nn hρ_cap

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged3
