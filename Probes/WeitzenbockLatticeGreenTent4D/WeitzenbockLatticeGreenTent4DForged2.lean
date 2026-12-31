/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Forged Control 2 for `Aperanton.WeitzenbockLatticeGreenTent4D`

Bends `sum_mul_lapZ4_eq_sum_lapZ4_mul` (`WLGT2a`) by omitting `hsupp : ∀ x, x ∉ boxZ4 K → u x = 0`.
Countermodel: at `K = 0`, take `g ≡ 1` (`lapZ4 g ≡ 0`, so RHS `= 0`) and `u x = 1` iff
`infNormZ4 x ≤ 1` (`u ≡ 1` on `boxZ4 1`, `u = 0` outside `boxZ4 1`); at boundary sites of
`boxZ4 1`, `lapZ4 u x < 0`, so LHS `< 0 ≠ 0`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.WeitzenbockLatticeGreenTent4D.Forged2

open Finset BigOperators
open Aperanton.WeitzenbockLatticeGreenTent4D

noncomputable section

theorem forged_sbp_without_support {K : ℕ} (g u : SiteZ4 → ℝ) :
    (∑ x ∈ boxZ4 (K + 1), g x * lapZ4 u x) =
      ∑ x ∈ boxZ4 (K + 1), lapZ4 g x * u x :=
  @sum_mul_lapZ4_eq_sum_lapZ4_mul K g u

end

end Aperanton.WeitzenbockLatticeGreenTent4D.Forged2
