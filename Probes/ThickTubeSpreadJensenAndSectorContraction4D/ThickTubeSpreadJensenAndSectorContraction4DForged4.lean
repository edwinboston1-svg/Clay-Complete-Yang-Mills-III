/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

/-!
# Control 4 of `ThickTubeSpreadJensenAndSectorContraction4D`

Weakens `y ≤ 1 / 281` to `y ≤ 1 / 240` in `sun_neutralCold140_and_twistLeak281_contraction`
(exceeding the `1 / 69` non-contracting threshold).
-/

set_option autoImplicit false

namespace Aperanton.ThickTubeSpreadJensenAndSectorContraction4DForged4

open Aperanton.LatticeGaugeModel4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

theorem forged4 {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {y : ℝ} (hy0 : 0 ≤ y) (hy_bad : y ≤ 1 / 240)
    (hB : letI : NeZero n := ⟨by omega⟩
      SectorCold (secH (SUNGroup n) (sunFundRep n) β L (sunTwist n))
        (secF (SUNGroup n) (sunFundRep n) β L (sunTwist n)) 0 (1 / 140))
    (hrat : letI : NeZero n := ⟨by omega⟩
      ∀ a : Fin 3 → ZMod n, a ≠ 0 →
        |Zt (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxHalf4D L) (sunTwist n a) /
            wilsonPartition4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β (boxHalf4D L) -
          1| ≤ y) :
    swapDefect4D (SUNGroup n) (sunGaugeCarrier n hn).wilsonPlaq β (16 * L) ≤ 1 / 80 :=
  (sun_neutralCold140_and_twistLeak281_contraction hn hβ L hy0 hy_bad hB hrat).2.2.1

end Aperanton.ThickTubeSpreadJensenAndSectorContraction4DForged4
