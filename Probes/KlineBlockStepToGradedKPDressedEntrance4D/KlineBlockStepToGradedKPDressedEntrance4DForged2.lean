/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

/-!
# Control 2 of `KlineBlockStepToGradedKPDressedEntrance4D`

Weakens `1 ≤ β` to `0 ≤ β` in `faithfulCarrier_klineLargeField_tail_evenBox` (`β ^ 144 = 0` at
`β = 0`, violating positivity of the large-field integral for `ε < 3`).
-/

set_option autoImplicit false

namespace Aperanton.KlineBlockStepToGradedKPDressedEntrance4DForged2

open Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.CarrierSmallBallRate4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

theorem forged2 {β θ : ℝ} (a ε : ℝ) (hβ_bad : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ((∫ V' : Link4D (boxFull4D 1) → SUNGroup 3,
        klineLargeFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3)
          (N := boxFull4D (3 * 1)) β a ε V'
          ∂(linkHaar4D (SUNGroup 3) (boxFull4D 1))) /
      wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β
        (boxFull4D (3 * 1)) ≤
      (7776 * ((1 : ℕ) : ℝ) ^ 4) * (carrierRateConst 3 * β ^ (3 * 3 * 16)) *
        Real.exp (-(θ * ε))) :=
  (faithfulCarrier_klineLargeField_tail_evenBox (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))).2.1
    1 a ε hβ_bad hθ0 hθβ

end Aperanton.KlineBlockStepToGradedKPDressedEntrance4DForged2
