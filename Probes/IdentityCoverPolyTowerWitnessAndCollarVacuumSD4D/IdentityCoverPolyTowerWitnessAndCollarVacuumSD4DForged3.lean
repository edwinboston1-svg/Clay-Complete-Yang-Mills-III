/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

/-!
# Forged Control 3 for `Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D`

Drops the cold-vacuum shift bound `|annulusCondCentred ... z 1| ≤ c_vac * r_pow` (replacing it by
`0 ≤ c_vac * r_pow`) in `annulusCondCentred_eq_collarDiff_add_coldVacuum` (`PTVS3a`). Countermodel
(`K5c` in `Probe`): at `W = 1`, `annulusCollarDiff = 0` while `annulusCondCentred ... 1 = 1 > 0`.
Must fail (`LEAN_RC=1`).

## What this file does not prove
Intentionally forged negative test; does not compile.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DForged3

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

theorem forged_drop_coldVacuum_shift_in_annulus_split
    (s : SUNGroup 2 → ℝ) (β : ℝ) {M R : ℕ} [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → SUNGroup 2) → ℝ)
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → SUNGroup 2)
    (c_col c_vac r_pow Y_col : ℝ) (L_w : ℕ)
    (hc_col : 0 ≤ c_col) (hc_vac : 0 ≤ c_vac) (hr_pow : 0 ≤ r_pow) (hY : 0 ≤ Y_col)
    (hcol : |annulusCollarDiff (SUNGroup 2) s β M R ψ z W| ≤ c_col * r_pow * Y_col ^ L_w)
    (hvac_bad : 0 ≤ c_vac * r_pow) :
    |annulusCondCentred (SUNGroup 2) s β M R ψ z W| ≤
      (c_col + c_vac) * r_pow * (Y_col + 1) ^ L_w :=
  (annulusCondCentred_eq_collarDiff_add_coldVacuum (SUNGroup 2) s β (M := M) (R := R) ψ z).2.2.2
    W (c_col := c_col) (c_vac := c_vac) (r_pow := r_pow) (Y_col := Y_col) L_w
    hc_col hc_vac hr_pow hY hcol hvac_bad

end Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DForged3
