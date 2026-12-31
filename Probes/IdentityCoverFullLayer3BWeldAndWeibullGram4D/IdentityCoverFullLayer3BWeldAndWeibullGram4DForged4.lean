/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

/-!
# Forged Control 4: Bending `AllPrimary18Tuple4D` to Electric-Magnetic `.curvQuad 0 1 2 3` (`§9AV`)

Proves the real countermodel showing electric-magnetic curvature tag `.curvQuad 0 1 2 3` lies
outside `IsPrimary18Channel4D` / `AllPrimary18Tuple4D` (where `§9AV` shows exact single-site
reflection fails and asymptotic `hrefl_sc_asymp` is required), and verifies that passing
`![embedTag4D (.curvQuad 0 1 2 3)]` into `hrefl_sc_asymp_primary18_zero` is rejected by the kernel.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DForged4

open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

noncomputable section

/-- Real countermodel (`§9AV`): electric-magnetic curvature tag `embedTag4D (.curvQuad 0 1 2 3)` is
    outside `IsPrimary18Channel4D` and `![embedTag4D (.curvQuad 0 1 2 3)]` violates
    `AllPrimary18Tuple4D`. -/
theorem countermodel_curvQuad_not_primary18 :
    ¬ IsPrimary18Channel4D (embedTag4D (.curvQuad 0 1 2 3)) ∧
    ¬ AllPrimary18Tuple4D ![embedTag4D (.curvQuad 0 1 2 3)] :=
  ⟨id, fun h ↦ h 0⟩

/-- Intentional bent invocation: passes `h_bent : ∀ _ : Fin 1, True` where
    `AllPrimary18Tuple4D ![embedTag4D (.curvQuad 0 1 2 3)]` is required. -/
def forged4_bent_curvQuad_tuple
    (base : CurvatureRenormTower4D)
    (higherEmbed : (Σ _ : PEmpty, Fin (4 ^ 0)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (h_bent : ∀ _ : Fin 1, True) :=
  let F3 := sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)
  (hrefl_sc_asymp_primary18_zero su3IsCompactConnectedSimpleLieGroup F3 F3 rfl
    1 2 6 (fun _ ↦ 0) (fun _ ↦ 1) id base fullChanDim4D
    (higherRank := fun _ : PEmpty ↦ 0) higherEmbed).1
    1 ![embedTag4D (.curvQuad 0 1 2 3)]
    h_bent

end

end Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DForged4
