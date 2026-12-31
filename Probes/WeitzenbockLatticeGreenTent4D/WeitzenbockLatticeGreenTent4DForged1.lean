/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Forged Control 1 for `Aperanton.WeitzenbockLatticeGreenTent4D`

Bends `weitzenbock_skewTwoFormZ4` (`WLGT1b`) by omitting `hskew : ∀ a b y, F b a y = -(F a b y)`.
Countermodel: take constant symmetric `F a b y := if a = 0 ∧ b = 0 then y 0 else 0`; for symmetric
non-skew `F`, cyclic permutation does not flip sign and the skew Weitzenböck identity fails.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.WeitzenbockLatticeGreenTent4D.Forged1

open Finset BigOperators
open Aperanton.WeitzenbockLatticeGreenTent4D

noncomputable section

theorem forged_weitzenbock_without_skew (F : Fin 4 → Fin 4 → SiteZ4 → ℝ)
    (μ ν : Fin 4) (x : SiteZ4) :
    -(lapZ4 (F μ ν) x) =
      fwdDiffZ4 μ (coDerivZ4 F ν) x - fwdDiffZ4 ν (coDerivZ4 F μ) x -
        ∑ κ : Fin 4, bwdDiffZ4 κ (bianchiDefectZ4 F κ μ ν) x :=
  weitzenbock_skewTwoFormZ4 F μ ν x

end

end Aperanton.WeitzenbockLatticeGreenTent4D.Forged1
