/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-!
# Control 4 of `AxisSwapSymmetryGapAndKlineGradedKPDischarge4D`

Relaxes `2 * η_h + η_f ≤ 11 / 720` to `2 * η_h + η_f ≤ 1 / 40` in
`klineZeroWire_antiCheat_requires_fineCold_4D` (exceeding the `1 / 45` optimal doubling bar).
-/

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged4

open Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

theorem forged4 {β c_bulk η_h η_f : ℝ} (hβ1 : 1 ≤ β) (hη_bad : 2 * η_h + η_f ≤ 1 / 40)
    (hm_h : ∀ V_h : Link4D (boxHalf4D (2 * 1)) → SUNGroup 3,
      |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3)
          (N := boxHalf4D (3 * (2 * 1))) (M := boxHalf4D (2 * 1))
          β 0 (klineBalabanEpsilon4D 3 1 β) V_h) -
        c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * 1))) : ℝ)| ≤ η_h)
    (hm_f : ∀ V_f : Link4D (boxFull4D (2 * 1)) → SUNGroup 3,
      |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3)
          (N := boxFull4D (3 * (2 * 1))) (M := boxFull4D (2 * 1))
          β 0 (klineBalabanEpsilon4D 3 1 β) V_f) -
        c_bulk * (Fintype.card (Site4D (boxFull4D (2 * 1))) : ℝ)| ≤ η_f) :
    swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (6 * 1) ≤
      1 / 45 ∧
    swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (96 * 1) ≤
      1 / 80 :=
  (klineZeroWire_antiCheat_requires_fineCold_4D
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))).2 1 hβ1 hη_bad hm_h hm_f

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged4
