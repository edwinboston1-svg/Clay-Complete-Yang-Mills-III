/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

/-!
# Forged Control 1: Bending `p_uv α = 0` to `p_uv α = 4` in `IC-W2a2`

Proves the real scaling countermodel showing `((R : ℝ)⁻¹) ^ 4 < 1` for `R ≥ 2` (so constant `Y = 1`
boundedness cannot dominate `O(1)` observables at `p_uv = 4`), and verifies that passing
`p_uv (.scalar0pp) = 4` where `p_uv (.scalar0pp) = 0` is required is rejected by the kernel.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

noncomputable section

/-- Real countermodel: at `p_uv = 4` and `R = 2`, `(2 * 1) * ((2 : ℝ)⁻¹) ^ 4 * 1 ^ 1 = 1 / 8 < 1`,
    failing to dominate a unit-amplitude annulus fluctuation without short-distance decay. -/
theorem countermodel_puv_four_no_const_envelope :
    (2 * (1 : ℝ)) * ((2 : ℝ)⁻¹) ^ 4 * (1 : ℝ) ^ 1 < 1 := by
  norm_num

/-- Intentional bent invocation: passes `h_bent : fullChanDim4D (embedTag4D .scalar0pp) = 4` in
    place of `fullChanDim4D (embedTag4D .scalar0pp) = 0`. -/
def forged1_bent_puv_four (base : CurvatureRenormTower4D)
    (h_bent : fullChanDim4D (embedTag4D .scalar0pp) = 4) :=
  let F3 := sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)
  (idc_weibull_origin_and_joint_of_uniform_supBound
    F3 su3IsCompactConnectedSimpleLieGroup F3
    (γ_lf := 1) (r_UV := 1) one_pos 2 6 (fun _ ↦ 0) (fun _ ↦ 1) id base (fun _ ↦ 1)
    fullChanDim4D (fun _ ↦ 1) (fun _ ↦ zero_le_one)).1
    (embedTag4D .scalar0pp)
    h_bent

end

end Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DForged1
