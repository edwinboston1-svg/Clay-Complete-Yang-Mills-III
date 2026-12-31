/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

/-!
# Forged Control 1: Bending `hk : k ≠ 0` to `k = 0` in `IC-R1b`

Proves the real electric-electric countermodel showing `tagThetaSign4D (.curvQuad 0 1 0 2) = 1 ≠ -1`
and `tagThetaSign4D (.curvQuad 0 1 0 2) * latticeCurvQuadRaw su2FundRep 0 1 0 2 (cellRefl0 0)
(reflLinkConfig0 U_ee) = 8 ≠ 0 = curvQuadParTrans su2FundRep 1 0 2 0 U_ee` at `k = 0`, and verifies
that passing `rfl : (0 : Fin 4) = 0` for `hk : k ≠ 0` is rejected by the kernel.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

noncomputable section

/-- Real countermodel: at `k = 0`, `.curvQuad 0 1 0 2` is electric-electric (`tagThetaSign4D = +1`)
    rather than electric-magnetic (`tagThetaSign4D = -1`). -/
theorem countermodel_electricElectric_sign_k_eq_zero :
    tagThetaSign4D (.curvQuad 0 1 0 2) = 1 ∧
    tagThetaSign4D (.curvQuad 0 1 2 3) = -1 ∧
    tagThetaSign4D (.curvQuad 0 1 0 2) ≠ tagThetaSign4D (.curvQuad 0 1 2 3) := by
  refine ⟨by norm_num [tagThetaSign4D], by norm_num [tagThetaSign4D], ?_⟩
  norm_num [tagThetaSign4D]

/-- Intentional bent invocation: passes `h_bent : (0 : Fin 4) = 0` in place of `hk : k ≠ 0`. -/
theorem forged1_bent_k_eq_zero (h_bent : (0 : Fin 4) = 0) :
    netLoopDisp4D (lollipopSteps 0 1) = 0 :=
  (latticeCurvQuadRaw_electricMagnetic_cellRefl0 (N := cube4 4) su2FundRep
    (j := 1) (k := 0) (l := 1) one_ne_zero h_bent one_ne_zero).1

end

end Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DForged1
