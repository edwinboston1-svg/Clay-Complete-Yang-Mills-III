/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

/-!
# Forged Control 2 for `All20FamiliesLayer3ATransferMasterWeld4D`

Drops `Function.Injective π_G` (weakening `Function.Bijective π_G` to `Function.Surjective π_G`)
in `pullbackFaithfulCarrierOfBijective`. Must fail with `errors = 1, warnings = 0, mvars = 0`
(refuted in `Probe` by `sun2ToSO3Group : SUNGroup 2 →* SONGroup 3`, where `sun2NegOne ≠ 1` maps to
`1`).
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesLayer3ATransferMasterWeld4DForged2

open Aperanton.CompactSimpleGaugeData4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

noncomputable def forged2_pullback_surjective_without_injective
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G) :
    FaithfulGaugeCarrier G_sc d :=
  pullbackFaithfulCarrierOfBijective F π_G hπG_cont hπG_surj

end Aperanton.All20FamiliesLayer3ATransferMasterWeld4DForged2
