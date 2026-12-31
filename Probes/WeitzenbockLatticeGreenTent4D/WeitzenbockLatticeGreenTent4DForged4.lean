/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Forged Control 4 for `Aperanton.WeitzenbockLatticeGreenTent4D`

Bends `tentAnnulusWeight_abs_le_inv_pow4` (`WLGT3b`) by omitting `hχ_d2 : |lapZ4 χ y| ≤ C_χ2 / R^2`.
Countermodel: at `R = 2`, take `G_z4 ≡ 1` (`C_0 = 4`, `C_1 = 0`), `C_χ1 = 2`, `C_χ2 = 0`, and a
kinked `χ` with `χ y = 0` and `χ (shiftZ4 y 0) = 1` (`|lapZ4 χ y| = 1 > 0`); then
`|tentAnnulusWeight G_z4 χ y| = 1 > (4 * 0 + 8 * 0 * 2) / 16 = 0`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.WeitzenbockLatticeGreenTent4D.Forged4

open Aperanton.WeitzenbockLatticeGreenTent4D

noncomputable section

theorem forged_weight_bound_without_lap_chi {R : ℕ} (hR : 1 ≤ R)
    (G_z4 χ : SiteZ4 → ℝ) {C_0 C_1 C_χ1 C_χ2 : ℝ}
    (hC0 : 0 ≤ C_0) (hC1 : 0 ≤ C_1) (hχ1 : 0 ≤ C_χ1) (hχ2 : 0 ≤ C_χ2)
    {y : SiteZ4}
    (hG0 : |G_z4 y| ≤ C_0 / (R : ℝ) ^ 2)
    (hG1 : ∀ μ : Fin 4,
      |G_z4 (shiftZ4 y μ) - G_z4 y| ≤ C_1 / (R : ℝ) ^ 3 ∧
      |G_z4 (unshiftZ4 y μ) - G_z4 y| ≤ C_1 / (R : ℝ) ^ 3)
    (hχ_d1 : ∀ μ : Fin 4,
      |χ (shiftZ4 y μ) - χ y| ≤ C_χ1 / (R : ℝ) ∧
      |χ (unshiftZ4 y μ) - χ y| ≤ C_χ1 / (R : ℝ)) :
    |tentAnnulusWeight G_z4 χ y| ≤ (C_0 * C_χ2 + 8 * C_1 * C_χ1) / (R : ℝ) ^ 4 :=
  tentAnnulusWeight_abs_le_inv_pow4 hR G_z4 χ hC0 hC1 hχ1 hχ2 hG0 hG1 hχ_d1

end

end Aperanton.WeitzenbockLatticeGreenTent4D.Forged4
