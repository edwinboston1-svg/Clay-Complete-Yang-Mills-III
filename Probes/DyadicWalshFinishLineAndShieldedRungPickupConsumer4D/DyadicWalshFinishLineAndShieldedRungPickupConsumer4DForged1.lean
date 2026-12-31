/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

/-!
# Forged Negative Control for `DyadicWalshFinishLineAndShieldedRungPickupConsumer4D`

Instantiates `trajCondExpectW_denom_pos` on `SU2Group`, `cube4 2`, `r = 1`, `weight = 1` first,
then claims the strictly false non-positivity inequality on that denominator. Rejected with a
`Type mismatch` at the claim (`LEAN_RC=1`).
-/

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

namespace Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumerForged1

noncomputable section

theorem forged_trajCondExpectW_denom_nonpos
    (ω : TrajLink4D (cube4 2) 1 → SU2Group) :
    (∫ u_in : Subtype (fun _ : TrajLink4D (cube4 2) 1 ↦ True) → SU2Group,
      (1 : ℝ) ∂(trajSetHaar SU2Group (cube4 2) 1 (fun _ ↦ True))) ≤ 0 := by
  have htrue : 0 < (∫ u_in : Subtype (fun _ : TrajLink4D (cube4 2) 1 ↦ True) → SU2Group,
      (1 : ℝ) ∂(trajSetHaar SU2Group (cube4 2) 1 (fun _ ↦ True))) :=
    trajCondExpectW_denom_pos SU2Group (cube4 2) 1
      (weight := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_lt_one) (fun _ ↦ True) ω
  exact htrue

end

end Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumerForged1
