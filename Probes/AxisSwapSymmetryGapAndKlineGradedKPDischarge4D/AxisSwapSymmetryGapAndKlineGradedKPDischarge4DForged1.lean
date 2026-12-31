/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-!
# Control 1 of `AxisSwapSymmetryGapAndKlineGradedKPDischarge4D`

Drops `0 < w i` to `0 ≤ w i` in `axisSwap01_slice23_ymCov4D_eq_and_spectral_gap_transfer`
(decoupled `w i = 0` modes can carry arbitrarily large `r i > Real.exp (-m_sp)`).
-/

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

theorem forged1 {w r : Fin 1 → ℝ} {Z_wrap C_sp m_sp : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hr_nn : ∀ j, 0 ≤ r j) (hZ : 0 ≤ Z_wrap)
    (hspec : ∀ (L : ℕ) [NeZero L] (d : ℕ), 1 ≤ d → d ≤ L →
      (∑ j : Fin 1, w j * (r j) ^ d) / (1 + Z_wrap) ≤
        ymCov4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) 1 (boxFull4D L)
          (timeSlice23Obs (charPlaq (SUNGroup 2) (sunFundRep 2)) L 0)
          (timeSlice23Obs (charPlaq (SUNGroup 2) (sunFundRep 2)) L (d : ZMod (2 * L))))
    (hsp : ∀ (L : ℕ) [NeZero L] (d : ℕ), 1 ≤ d → d ≤ L →
      ymCov4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) 1 (boxFull4D L)
        (space1Slice23Obs (charPlaq (SUNGroup 2) (sunFundRep 2)) L 0)
        (space1Slice23Obs (charPlaq (SUNGroup 2) (sunFundRep 2)) L (d : ZMod (2 * L))) ≤
        C_sp * Real.exp (-m_sp * (d : ℝ)))
    (hw_bad : 0 ≤ w 0) :
    r 0 ≤ Real.exp (-m_sp) :=
  (axisSwap01_slice23_ymCov4D_eq_and_spectral_gap_transfer
    (charPlaq_conj (SUNGroup 2) (sunFundRep 2))
    (charPlaq_inv (SUNGroup 2) (sunFundRep 2)) 1).2.2 hw_nn hr_nn hZ hspec hsp 0 hw_bad

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged1
