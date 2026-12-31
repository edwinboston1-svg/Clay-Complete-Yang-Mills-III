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

/-- Forged probe 2: omits `Qᵀ * Q = 1` orthogonality in
    `kline_twoLoop_orthogonal_gauge_invariance_4D`. Must fail with 1 error and `0 ?m`. -/
theorem forged2_omits_orthogonality {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℝ) (G Q : Matrix (Fin n) (Fin n) ℝ) :
    wickCubic1PRTerm
      (fun a b c ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Q a i * Q b j * Q c k * T i j k)
      (Q * G * Qᵀ) = wickCubic1PRTerm T G :=
  (kline_twoLoop_orthogonal_gauge_invariance_4D T G Q (rfl : (0 : ℝ) = 0)).1

end Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D
