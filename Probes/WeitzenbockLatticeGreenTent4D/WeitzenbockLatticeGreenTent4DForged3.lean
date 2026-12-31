/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Forged Control 3 for `Aperanton.WeitzenbockLatticeGreenTent4D`

Bends `discrete_green_tent_annulus_representation` (`WLGT2d`) by omitting `hGreen`
(`∀ x, -(lapZ4 G_z4 x) = if x = 0 then 1 else 0`).
Countermodel: take `G_z4 ≡ 0`, `R = 1`, `χ` supported in `boxZ4 1` with `χ 0 = 1`, and `F ≡ 1`;
then `tentAnnulusWeight 0 χ ≡ 0` and `G_z4 * χ * (-lapZ4 F) ≡ 0`, giving `1 = 0`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.WeitzenbockLatticeGreenTent4D.Forged3

open Finset BigOperators
open Aperanton.WeitzenbockLatticeGreenTent4D

noncomputable section

theorem forged_green_rep_without_fundamental_solution {R : ℕ} (hR : 1 ≤ R)
    (G_z4 χ F : SiteZ4 → ℝ)
    (hχ_in : ∀ x ∈ boxZ4 (R + 1), χ x = 1)
    (hχ_out : ∀ x, x ∉ boxZ4 (2 * R - 1) → χ x = 0) :
    F 0 =
      (∑ y ∈ annulusZ4 (R + 1) (2 * R), tentAnnulusWeight G_z4 χ y * F y) +
        ∑ x ∈ boxZ4 (2 * R), G_z4 x * χ x * (-(lapZ4 F x)) :=
  discrete_green_tent_annulus_representation hR G_z4 χ F hχ_in hχ_out

end

end Aperanton.WeitzenbockLatticeGreenTent4D.Forged3
