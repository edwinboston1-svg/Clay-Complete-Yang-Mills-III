/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

/-!
# Forged Control 4 for `Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D`

Bends `∀ x ∈ l, |mu x| ≤ B` to `∀ _x ∈ l, 0 ≤ B` in `centeredSublistMix_abs_sum_le_two_mul_pow`
(`PTVS1a-2`). Countermodel (`K5d` in `Probe`): `mu ≡ 3`, `B = 1`, `l = [0, 1]` gives
`1 + (3 + 3) = 7 > 4 = (2 * 1) ^ 2`. Must fail with `LEAN_RC=1`.

## What this file does not prove
Intentionally forged negative test; does not compile.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DForged4

open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

theorem forged_sublist_mix_bound_without_mean_cap
    (mu : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (l : List ℕ)
    (hmu_bad : ∀ _x ∈ l, 0 ≤ B) :
    B ^ l.length + ((centeredSublistMix mu l).map fun q ↦ |q.1| * B ^ q.2.length).sum ≤
      (2 * B) ^ l.length :=
  centeredSublistMix_abs_sum_le_two_mul_pow (α := ℕ) mu (B := B) hB l hmu_bad

end Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DForged4
