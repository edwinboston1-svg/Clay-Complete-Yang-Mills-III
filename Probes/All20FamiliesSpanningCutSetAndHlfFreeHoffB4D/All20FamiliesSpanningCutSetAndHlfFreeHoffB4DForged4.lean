/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

/-!
# Forged Control 4 for `Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D`

Bends `1 ≤ β` to `0 ≤ β` in `faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox` on
`SUNGroup 3` (`cube4 4`). Must fail with `1` type error and `0` `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

noncomputable section

private def su3F : FaithfulGaugeCarrier (SUNGroup 3) 3 :=
  sunFaithfulGaugeCarrier 3 (by decide)

theorem forged4_bend_beta_ge_one
    {β : ℝ} (hβ : 0 ≤ β) (cls : PlaqClass24) (J : Finset (Plaquette4D (cube4 4)))
    (hJ : ∀ p ∈ J, plaqTransverseClass p = cls) :
    ymExpect4D (SUNGroup 3) su3F.wilsonPlaq β (cube4 4)
        (fun U ↦ ∏ p ∈ J, Real.exp (β * ((3 : ℝ) -
          su3F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      (carrierRateConst 3 * β ^ (3 * 3 * 16)) ^ J.card := by
  have h := (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox su3F).2
    (N := cube4 4) (fun _ ↦ 2) (fun _ ↦ rfl) (β := β) (θ := β)
  exact h hβ hβ le_rfl cls J hJ

end

end Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DForged4
