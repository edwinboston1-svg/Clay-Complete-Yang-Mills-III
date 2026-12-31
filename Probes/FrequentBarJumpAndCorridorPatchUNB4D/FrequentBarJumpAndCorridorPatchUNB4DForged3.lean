/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentBarJumpAndCorridorPatchUNB4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged Control 3 for `Aperanton.FrequentBarJumpAndCorridorPatchUNB4D`

Countermodel: bends `T₀.Φ_loc = (fun _ ↦ 0)` in `bcStarOmittingCorridor4D_of_zeroPatch` to the
`#9 BC*` patch `T₀.Φ_loc = singleSiteAdjointPatch4D ... (9 / 10)`. By `FBJC2b`
(`not_bcStarOmittingCorridor4D_of_bcStar`), that record violates `bcStarOmittingCorridor4D`.

## What this file does not prove

Negative forged control (`LEAN_RC=1`, `1` error, `0` warnings); must fail to compile.
-/

set_option autoImplicit false

namespace Aperanton.FrequentBarJumpAndCorridorPatchUNB4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.Peristrophe
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D
open Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

theorem forged_bcStar_included_in_corridor
    (T_bc : GeneralRangeCoupledExitTheory (SUNGroup 2) 2
      (sunFaithfulGaugeCarrier 2 (Nat.le_refl 2)) 2 4 16)
    (hbc_bad : T_bc.Φ_loc =
      singleSiteAdjointPatch4D (sunFaithfulGaugeCarrier 2 (Nat.le_refl 2))
        2 (Nat.le_refl 2) (9 / 10)) :
    bcStarOmittingCorridor4D (SUNGroup 2) 2
      (sunFaithfulGaugeCarrier 2 (Nat.le_refl 2)) 2 (Nat.le_refl 2) 4 16 T_bc :=
  @bcStarOmittingCorridor4D_of_zeroPatch (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 (sunFaithfulGaugeCarrier 2 (Nat.le_refl 2)) 2 (Nat.le_refl 2) 4 16 inferInstance T_bc hbc_bad

end Aperanton.FrequentBarJumpAndCorridorPatchUNB4DForged3
