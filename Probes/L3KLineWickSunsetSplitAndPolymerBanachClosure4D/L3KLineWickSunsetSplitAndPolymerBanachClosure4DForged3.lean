/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

set_option autoImplicit false

namespace Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

open Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D
open Matrix

/-- Forged probe 3: omits `h12` symmetry of `T` in `gaussian_cubicSunset_1PR_1PI_exact_decomp_4D`.
    Must fail with 1 error and `0 ?m`. -/
theorem forged3_omits_T_symmetry {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℝ)
    (h23 : ∀ a b c, T a b c = T a c b)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ wickCubic1PITerm T (Bᵀ * B) :=
  (gaussian_cubicSunset_1PR_1PI_exact_decomp_4D T (rfl : (0 : ℝ) = 0) h23 B).2.2.1

end Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D
