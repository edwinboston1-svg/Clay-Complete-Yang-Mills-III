/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExteriorBandChessboardCutoff4D

/-!
# Forged Control 3: Exteriority Radius `r_in` Bent to `r_in + 2` in `extBandCutoff_congr_exterior`

Countermodel: `extBandPlaqs 12 2 5` reads plaquettes at basepoint distance `4 = 2 + 2`, whose links
belong to `ballLinkPred 12 4 0`, so changing links inside `B_4(0)` alters `extBandCutoff`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ExteriorBandChessboardCutoff4D

example (F : FaithfulGaugeCarrier SU2Group 2)
    {U₁ U₂ : Link4D (cube4 12) → SU2Group}
    (hU_bad : ∀ e : Link4D (cube4 12), ¬ ballLinkPred 12 4 0 e → U₁ e = U₂ e) :
    extBandCutoff F (1 / 10) (1 / 10) 12 2 5 U₁ =
      extBandCutoff F (1 / 10) (1 / 10) 12 2 5 U₂ :=
  extBandCutoff_congr_exterior F (1 / 10) (1 / 10)
    (M := 12) (r_in := 2) (r_out := 5) (U₁ := U₁) (U₂ := U₂) hU_bad
