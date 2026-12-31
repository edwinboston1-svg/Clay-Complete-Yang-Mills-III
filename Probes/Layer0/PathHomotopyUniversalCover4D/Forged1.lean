/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PathHomotopyUniversalCover4D

/-!
# Forged Control 1 for `Aperanton.PathHomotopyUniversalCover4D`

Bends the sheet-count conclusion of `simplyConnected_cover_of_cartanCover` from `pi1Order = 1` to
`2` on the identity cover of `UnivCover su2IsCompactConnectedSimpleLieGroup` (genuinely false since
`Nat.card (MonoidHom.id _).ker = 1 ≠ 2`; must fail with `rc = 1`).
-/

open Aperanton.ClayYangMillsDefs
open Aperanton.PathHomotopyUniversalCover4D

noncomputable section

theorem forged1_bent_sheet_count :
    Nat.card (MonoidHom.id (UnivCover su2IsCompactConnectedSimpleLieGroup)).ker = 2 :=
  ((simplyConnected_cover_of_cartanCover
    (univCoverIsCompactConnectedSimpleLieGroup su2IsCompactConnectedSimpleLieGroup)
    (univCoverIsCompactConnectedSimpleLieGroup su2IsCompactConnectedSimpleLieGroup)
    (MonoidHom.id (UnivCover su2IsCompactConnectedSimpleLieGroup))
    continuous_id Function.surjective_id
    (le_of_eq_of_le MonoidHom.ker_id bot_le) rfl
    (univCover_quotientDatum_pi1Order su2IsCompactConnectedSimpleLieGroup)).2.2.2.2.1).trans
    (univCover_quotientDatum_pi1Order su2IsCompactConnectedSimpleLieGroup)

end
