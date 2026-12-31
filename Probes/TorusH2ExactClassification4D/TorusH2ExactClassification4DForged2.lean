/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TorusH2ExactClassification4D

/-!
# Control `Forged2` for `Aperanton.TorusH2ExactClassification4D`

The probe's `K1` with one bent piece: the count is claimed to be `32` where
`torus4D_H2_card_zmod_two` gives `64`. Lean must refuse the term with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.TorusH2ExactClassification4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.MonopoleFreeOpenCylinder4D (TorusH2)
open Aperanton.TorusH2ExactClassification4D

theorem forged2_card_thirty_two : Nat.card (TorusH2 (cube4 2) (ZMod 2)) = 32 :=
  torus4D_H2_card_zmod_two (cube4 2)

end Aperanton.TorusH2ExactClassification4DForged2
