/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

/-!
# Forged Control 2: Exponent `θ ≤ β` Bent to `θ ≤ 2 * β` in `OBKB4b`

Countermodel: at `θ = 2 * β > β`, `wilsonBoltzmann4D * exp(2 β (d - charPlaq))` flips the sign of
the plaquette action on that plaquette (`-β + 2β = +β`), breaking small-ball Gaussian domination.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4DForged2

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

theorem forged_overcritical_theta_kline_tail
    (L : ℕ) [NeZero L] {β θ : ℝ} (a ε : ℝ)
    (hβ1 : 1 ≤ β) (hθ0 : 0 ≤ θ) (hθ_bent : θ ≤ 2 * β) :
    (∫ V' : Link4D (boxFull4D L) → SUNGroup 2,
      klineLargeFieldEffBoltzmann4D (SUNGroup 2)
        (sunFaithfulGaugeCarrier 2 (Nat.le_refl 2)).rep
        (N := boxFull4D (3 * L)) β a ε V'
        ∂(linkHaar4D (SUNGroup 2) (boxFull4D L))) /
        wilsonPartition4D (SUNGroup 2)
          (sunFaithfulGaugeCarrier 2 (Nat.le_refl 2)).wilsonPlaq β (boxFull4D (3 * L)) ≤
      (96 * ((3 * L : ℕ) : ℝ) ^ 4) *
        (carrierRateConst 2 * β ^ (2 * 2 * 16)) * Real.exp (-(θ * ε)) :=
  (unconditional_bar45_and_allSimple_klineTail_4D (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2))
    (sunFaithfulGaugeCarrier 2 (Nat.le_refl 2))).2 L a ε hβ1 hθ0 hθ_bent

end Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4DForged2
