/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

/-!
# Forged Control 3 for `Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D`

Relaxes `1 <= β` to `0 <= β` in `su2_globalPlaqSmallFieldEvent_tail_and_truncation` (`FOSC4a`) on
`SUNGroup 2` (`cube4 4, ε = 1`, refuted at `β = 0` where `0 < p_bad` while the formula gives `0`).
Must fail with `LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

noncomputable section

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 (by decide)

theorem forged3_relax_one_le_beta_to_nonneg
    {β : ℝ} (hβ_nonneg : 0 ≤ β) :
    ymExpect4D (SUNGroup 2) su2F.wilsonPlaq β (cube4 4)
        (Set.indicator (globalPlaqSmallFieldEvent su2F 1 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤
      6 * (4 : ℝ) ^ 4 * carrierRateConst 2 * β ^ 64 * Real.exp (-(β * 1)) :=
  (su2_globalPlaqSmallFieldEvent_tail_and_truncation su2F).1
    (M := 4) (n := 2) (rfl : 4 = 2 * 2) (β := β) hβ_nonneg 1

end

end Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DForged3
