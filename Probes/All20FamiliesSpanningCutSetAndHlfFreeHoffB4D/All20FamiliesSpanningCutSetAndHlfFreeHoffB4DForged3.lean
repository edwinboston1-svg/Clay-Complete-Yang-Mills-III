/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

/-!
# Forged Control 3 for `Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D`

Drops `1 ≤ R` (instantiates `R = 0` with `0 ≤ 0`) in the separating-shell cut-set duality
`spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell`. Must fail with `1` type error and
`0` `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

noncomputable section

private def su3F : FaithfulGaugeCarrier (SUNGroup 3) 3 :=
  sunFaithfulGaugeCarrier 3 (by decide)

theorem forged3_drop_R_ge_one (U : Link4D (cube4 4) → SUNGroup 3) :
    U ∈ spanningCutSetGoodEvent4D su3F (1 / 4) 4 0 ↔
      ∃ S_cut : Finset (Site4D (cube4 4)),
        (∀ x ∈ S_cut, isSmallFieldSite4D su3F (1 / 4) U x ∧
          0 ≤ torusInfDist 4 0 x ∧ torusInfDist 4 0 x ≤ 0) ∧
        (∀ (π : List (Site4D (cube4 4))) (hne : π ≠ []),
          IsLInfPath4D 4 π →
          torusInfDist 4 0 (π.head hne) ≤ 0 →
          0 ≤ torusInfDist 4 0 (π.getLast hne) →
          ∃ x ∈ π, x ∈ S_cut) := by
  have h := (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell su3F (1 / 4)
    (M := 4) (R := 0)).2.2.2
  exact h (Nat.zero_le 0) U

end

end Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DForged3
